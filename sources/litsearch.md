# Prior work

Searches made on 2026-12-21 and 2026-12-22 for a proof, a refutation or an algorithm for Conjecture 1 of Bläsius, Feilhauer and Westenfelder: a minimum cut over all time, with one capacity change and no storage at vertices, can be computed in polynomial time. None of the works listed below resolves it. The searches have the limits stated at the end.

## Searches

| Date | Source | Query | Total | Read |
|---|---|---|---|---|
| 2026-12-22 | arXiv | dynamic flows time-dependent capacities | 59 | 59 |
| 2026-12-21 | arXiv | flows over time single capacity change polynomial | 1 | 1 |
| 2026-12-21 | arXiv | minimum cut over time time-varying capacities polynomial algorithm | 0 | 0 |
| 2026-12-21 | arXiv | Feilhauer flow | 4 | 4 |
| 2026-12-21 | hexagon | maximum dynamic flow time-varying capacity NP-hard one capacity change | 0 | 0 |
| 2026-12-22 | DataCite | Blasius AND (conjecture OR "dynamic flow") | 19 | 19 |
| 2026-12-22 | DataCite | "flows over time" AND (capacity OR cut) | 25 | 25 |
| 2026-12-21 | DataCite | Feilhauer AND (flow OR cut) | 4 | 4 |
| 2026-12-21 | OEIS | dynamic flow minimum cut capacity change | 0 | 0 |
| 2026-12-21 | Google Scholar | "Dynamic Flows with Time-Dependent Capacities" conjecture single capacity change | not given | 1 |
| 2026-12-21 | Google Scholar | Feilhauer dynamic flow capacity change infinite time minimum cut polynomial | not given | 10 |
| 2026-12-21 | Google Scholar | flows over time "time-dependent capacities" without storage single change polynomial time | not given | 10 |
| 2026-12-21 | CORE | dynamic flows time-dependent capacities minimum cut | 25923793 | 10 |
| 2026-12-22 | OpenAlex | works citing the arXiv version | 3 | 3 |
| 2026-12-22 | OpenAlex | works citing the proceedings version | 3 | 3 |

"Read" counts the records returned and screened by title and, where available, abstract. It does not mean that the full texts were read.

## Related works

* **Bläsius, Feilhauer and Westenfelder**, Dynamic Flows with Time-Dependent Capacities, [arXiv:2302.07657](https://arxiv.org/abs/2302.07657), CIAC 2023. The source of the problem. Vertices have no storage. Conjecture 1 is stated as open, and the abstract of the proceedings version keeps it.
* **Sheridan and Chawla**, Faster feasibility for dynamic flows and transshipments on temporal networks, [arXiv:2411.04906](https://arxiv.org/abs/2411.04906). Assumes infinite storage at every node and does not address the conjecture. The authors withdrew it on arXiv because of an error in the proof of Lemma 4.3. No proof here relies on it.
* **Chawla and Sheridan**, A Special Case of Maximum Flow over Time with Network Changes, SAND 2026, [doi:10.4230/LIPIcs.SAND.2026.23](https://doi.org/10.4230/LIPIcs.SAND.2026.23), [arXiv:2605.00277](https://arxiv.org/abs/2605.00277). A single change appears as an example before Lemma 10. Theorem 11 assumes uniform delays and unbounded storage on a finite horizon.
* **Fleischer**, Universally maximum flow with piecewise-constant capacities, Networks 38 (2001), 115–125, [doi:10.1002/net.1030](https://doi.org/10.1002/net.1030). Read in full in its 1998 technical report version (Columbia University, CORC TR-98-03). All transit times are zero, vertices may store flow up to a limit that may be zero, and the horizon is finite. With storage set to zero this model includes the elementary case of one change with every delay zero, where a static minimum cut on each side of the change suffices. The report has no result for nonzero delays or infinite time.
* **Kasslin and Berg**, Even flow in dynamic networks for wastewater treatment, [doi:10.1007/s10479-026-07461-x](https://doi.org/10.1007/s10479-026-07461-x). An applied linear programming study in which nodes store a limited amount of flow. Its abstract states no complexity result on the conjecture.

Three other works that cite the source paper treat different questions: cost models for traffic assignment ([arXiv:2612.15007](https://arxiv.org/abs/2612.15007)), project-and-lift methods for time-expanded networks (OpenAlex W7118013601) and the hardness of quickest flows with congestion-dependent transit times (OpenAlex W7242600360). The last two were judged from their abstracts and references.

## Limits

* The CORE query returned 10 records of a very large total, so it is only a sample.
* The separately typeset proceedings chapter was not available. The comparison used the arXiv version and the conference full version.
* Fleischer (2001) was read in its 1998 technical report version. The journal text was not compared with it.
* The full texts of the last two works above were not read.
* One more article that cites the source paper, on scheduling flow to collect the most value at vertices, could not be obtained. It is left out of the list, and nothing here relies on it.
* Theses and seminar notes at KIT, errata of the proceedings and printed monographs on flows over time were not searched. zbMATH was not queried.
