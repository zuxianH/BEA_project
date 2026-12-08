"""The reverse leg must receive the same AMP precision-floor setting."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from bae_bertini.reverse_check import track_back


class ReversePrecisionFloorTests(unittest.TestCase):
    def test_no_precision_decreases_is_forwarded(self):
        seen=[]
        with tempfile.TemporaryDirectory() as folder:
            folder=Path(folder)
            def runner(command,**kwargs):
                seen.extend(command)
                with (folder/'reverse_output.csv').open('w',newline='') as f:
                    writer=csv.writer(f);writer.writerow(['var','final_value']);writer.writerow(['x','(2, 0)'])
                return subprocess.CompletedProcess(command,0,'Success','')
            rows=[{'var':'x','Initialvar':'2','lambda0':'4','expression':'x**2-h','syt':'{{1}}'}]
            with patch.dict(os.environ,{'BERTINI_MAX_PRECISION_DECREASES':'0','BERTINI_DEFAULT_PRECISION':'200'}), \
                 patch('bae_bertini.reverse_check.subprocess.run',side_effect=runner):
                _,status=track_back(rows,{'x':'1'},'4','1',folder)
            self.assertEqual(status,'Success')
            self.assertIn('--max-precision-decreases',seen)
            self.assertEqual(seen[seen.index('--max-precision-decreases')+1],'0')
            self.assertEqual(seen[seen.index('--default-precision')+1],'200')


if __name__=='__main__':unittest.main()
