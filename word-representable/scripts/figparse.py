import sys, pymupdf, json
doc = pymupdf.open(sys.argv[1])
for pno, page in enumerate(doc):
    dr = page.get_drawings()
    words = page.get_text('words')
    print('page', pno, 'drawings', len(dr), 'words', len(words), 'size', page.rect)
    if len(dr) < 20: continue
    segs = []; circles = []
    for d in dr:
        for it in d['items']:
            if it[0] == 'l': segs.append((round(it[1].x,1), round(it[1].y,1), round(it[2].x,1), round(it[2].y,1)))
            elif it[0] == 'c': circles.append(d['rect'])
    rects = {}
    for d in dr:
        if any(it[0]=='c' for it in d['items']):
            r = d['rect']; rects[(round(r.x0,1),round(r.y0,1),round(r.x1,1),round(r.y1,1))] = 1
    json.dump({'segs': segs, 'nodes': list(rects), 'words': [w[:5] for w in words]}, open(f'fig_page{pno}.json','w'))
    print(' segs', len(segs), 'circle-shapes', len(rects))
