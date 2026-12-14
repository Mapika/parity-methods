"""Common CSV writer for the companion checks."""
import csv
def save(name,rows):
    with open(name+'.csv','w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0]);out.writeheader();out.writerows(rows)
