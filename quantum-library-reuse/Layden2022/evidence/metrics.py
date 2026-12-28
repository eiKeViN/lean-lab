"""Recompute descriptive counts, indexed by the stock/ source files.
Python 3.9+, no dependencies. All labelling is manual.
"""
import re, pathlib,csv,collections
root=pathlib.Path(__file__).resolve().parent
def counts(file):
 lines=(root.parent/"stock"/file).read_text().splitlines()
 thm=None
 rows=[]
 for i,l in enumerate(lines,1):
  m=re.match(r'^(?:private )?(?:theorem|lemma) (\S+)',l)
  if m: thm=m[1];body=False
  if not thm:continue
  if l and not m and not l.startswith(' '):thm=None;continue
  if not body:
   if ':= by' in l:body=True
   continue
  if not l.strip() or l.strip().startswith('--'):continue
  rows.append([file,thm,i,l])
 return rows
# Every inclusive interval is given one primary purpose.
q="""
32 E 记号
33 I 取得酉演化范数界
34-38 M 利用精确演化与总生成元对易
39-45 M 由三角不等式与次乘性得到单块界
46-47 E 标量等式与目标展开
48-52 M 两块取小
58-67 M 重复共轭的内部相消
68-74 I 负时间改写伴随并调用共轭误差
75-78 M 插入共轭演化拆分误差
79 I 调用夹乘收缩
88-90 I 实例化带精度参数的多步二阶界
91-92 M 合并端点界与二阶界
93-94 E 标量归一化
103 E 正数转换
104-106 I 给乘积组装酉性
107 M 合并三支上界
108-114 I 接合单步一阶界、幂误差与演化幂并调整对易子方向
115-117 E 清分母、记号与正性
118-131 M 比较双对易子并分别验证两个半步共轭等式
132 M 三角不等式
133-134 I 调用酉范数界
135 M 合并得到常数上界
"""
f="""
22-23 M 区分交织方向
24 I 左乘酉元保范
25-26 M 将幂交织用于误差分解
27-28 E 加法正规化
29 M 三角不等式与酉性
30 M 另一交织方向
31 I 右乘酉元保范
32-33 M 将幂交织用于误差分解
34-35 E 加法正规化
36 M 三角不等式与酉性
43 E 标量实例协调
44-48 I 普通对易子改写为共轭差并调用积分恒等式
49-51 M 对共轭积分取范数上界
57-58 E 标量实例与记号
59-60 I 取得精确演化酉性
61-66 M 利用精确演化与总生成元对易
67-69 M 单块对易子界
70-77 M 两块取小并结合半步
86-90 E 标量实例、记号与正性
91-92 I 取得半步与整步的酉性
93-99 M 同一生成元合并半步并区分交织方向
100-101 M 验证第一方向
102 E 乘法结合律正规化
103-104 M 验证第二方向
105 E 乘法结合律正规化
106-116 I 组装酉性、幂误差、二阶单步界和 adPow
117-118 M 合并端点界与二阶界
119-122 E 清分母与标量归一化
132-134 E 标量实例与记号
135-137 I 组装酉性与反厄米性
138 M 合并三支上界
139-145 I 接合单步一阶界、幂误差与演化幂并调整对易子方向
146-148 E 清分母与标量归一化
149-155 M 比较双对易子并选择半步方向
156 M 三角不等式
157-160 I 取得两个酉元的范数界
161 M 合并得到常数上界
176-197 I 厄米矩阵到反厄米生成元、标量和双对易子保范
"""
labels={'M':'数学','I':'接口','E':'工程'}
with (root/'proof-lines.csv').open('w',encoding='utf-8-sig',newline='') as fp:
 w=csv.writer(fp)
 w.writerow(['文件','证明','行号','类别','主要职责','原始代码'])
 for arm,spans in [('Q',q),('F',f)]:
  marks={}
  for ln in spans.strip().splitlines():
   block,l,note=ln.split(maxsplit=2)
   ends=list(map(int,block.split('-')))
   for i in range(ends[0],ends[-1]+1):
    assert i not in marks
    marks[i]=labels[l],note
  rows=counts(arm+'Proof.lean')
  stats=collections.defaultdict(collections.Counter)
  for file,thm,i,line in rows:
   k,note=marks.pop(i)
   w.writerow([file,thm,i,k,note,line])
   stats[thm][k]+=1
   stats['TOTAL'][k]+=1
  assert not marks,marks
  for name,c in stats.items():
   print(arm,name,*(c[x] for x in labels.values()),sum(c.values()))
