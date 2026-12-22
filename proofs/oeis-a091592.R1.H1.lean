import OMAReductions.R_oeis_a091592_R1

open  OMA.R_oeis_a091592_R1 in
theorem OMA.k (n P : ℕ) (h : n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) :
    ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime := ⟨P, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a091592_R1.H1 := by
  intro n h1 h2
  interval_cases n
  exacts [OMA.k _ 15137, OMA.k _ 15581, OMA.k _ 15641, OMA.k _ 15887, OMA.k _ 16139, OMA.k _ 16451,
    OMA.k _ 16649, OMA.k _ 16901, OMA.k _ 17189, OMA.k _ 17489, OMA.k _ 17747, OMA.k _ 17957,
    OMA.k _ 18251, OMA.k _ 18521, OMA.k _ 18911, OMA.k _ 19079, OMA.k _ 19379, OMA.k _ 19697,
    OMA.k _ 19889, OMA.k _ 20231, OMA.k _ 20477, OMA.k _ 20747, OMA.k _ 21059, OMA.k _ 21317,
    OMA.k _ 21611, OMA.k _ 22037, OMA.k _ 22271, OMA.k _ 22541, OMA.k _ 22859, OMA.k _ 23201,
    OMA.k _ 23537, OMA.k _ 23741, OMA.k _ 24107, OMA.k _ 24371, OMA.k _ 24917, OMA.k _ 24977,
    OMA.k _ 25301, OMA.k _ 25601, OMA.k _ 25931, OMA.k _ 26249, OMA.k _ 26681, OMA.k _ 26951,
    OMA.k _ 27239, OMA.k _ 27581, OMA.k _ 27917, OMA.k _ 28277, OMA.k _ 28571, OMA.k _ 29021,
    OMA.k _ 29387, OMA.k _ 29669, OMA.k _ 30011, OMA.k _ 30389, OMA.k _ 30839, OMA.k _ 31079,
    OMA.k _ 31391, OMA.k _ 31721, OMA.k _ 32057, OMA.k _ 32411, OMA.k _ 32801, OMA.k _ 33149,
    OMA.k _ 33587, OMA.k _ 34031, OMA.k _ 34259, OMA.k _ 34649, OMA.k _ 35051, OMA.k _ 35447,
    OMA.k _ 35729, OMA.k _ 36107, OMA.k _ 36527, OMA.k _ 36899, OMA.k _ 37307, OMA.k _ 37691,
    OMA.k _ 38237, OMA.k _ 38447, OMA.k _ 38921, OMA.k _ 39227, OMA.k _ 39827, OMA.k _ 40037,
    OMA.k _ 40427, OMA.k _ 40847, OMA.k _ 41231, OMA.k _ 41759, OMA.k _ 42071, OMA.k _ 42461,
    OMA.k _ 42899, OMA.k _ 43319, OMA.k _ 43781, OMA.k _ 44129, OMA.k _ 44531, OMA.k _ 45119,
    OMA.k _ 45587, OMA.k _ 45821, OMA.k _ 46271, OMA.k _ 46679, OMA.k _ 47147, OMA.k _ 47657,
    OMA.k _ 48119, OMA.k _ 48407, OMA.k _ 48857, OMA.k _ 49331, OMA.k _ 49739, OMA.k _ 50261,
    OMA.k _ 50891, OMA.k _ 51131, OMA.k _ 51719, OMA.k _ 52067, OMA.k _ 52541, OMA.k _ 52901,
    OMA.k _ 53549, OMA.k _ 53897, OMA.k _ 54401, OMA.k _ 54917, OMA.k _ 55331, OMA.k _ 55817,
    OMA.k _ 56207, OMA.k _ 56711, OMA.k _ 57191, OMA.k _ 57791, OMA.k _ 58109, OMA.k _ 58601,
    OMA.k _ 59051, OMA.k _ 59627, OMA.k _ 60089, OMA.k _ 60647, OMA.k _ 61151, OMA.k _ 61559,
    OMA.k _ 62129, OMA.k _ 62927, OMA.k _ 63029, OMA.k _ 63587, OMA.k _ 64151, OMA.k _ 64577,
    OMA.k _ 65027, OMA.k _ 65537, OMA.k _ 66107, OMA.k _ 66569, OMA.k _ 67139, OMA.k _ 67757,
    OMA.k _ 68207, OMA.k _ 68711, OMA.k _ 69191, OMA.k _ 69737, OMA.k _ 70379, OMA.k _ 70841,
    OMA.k _ 71327, OMA.k _ 71879, OMA.k _ 72467, OMA.k _ 73037, OMA.k _ 73607, OMA.k _ 74099,
    OMA.k _ 74609, OMA.k _ 75167, OMA.k _ 75707, OMA.k _ 76259, OMA.k _ 76829, OMA.k _ 77417,
    OMA.k _ 78137, OMA.k _ 78437, OMA.k _ 78977, OMA.k _ 79559, OMA.k _ 80147, OMA.k _ 80669,
    OMA.k _ 81281, OMA.k _ 81899, OMA.k _ 82469, OMA.k _ 83219, OMA.k _ 83561, OMA.k _ 84179,
    OMA.k _ 84809, OMA.k _ 85331, OMA.k _ 85931, OMA.k _ 86531, OMA.k _ 87119, OMA.k _ 87629,
    OMA.k _ 88259, OMA.k _ 88811, OMA.k _ 89519, OMA.k _ 90017, OMA.k _ 90617, OMA.k _ 91367,
    OMA.k _ 91811, OMA.k _ 92459, OMA.k _ 93131, OMA.k _ 93701, OMA.k _ 94307, OMA.k _ 94949,
    OMA.k _ 95789, OMA.k _ 96179, OMA.k _ 96737, OMA.k _ 97367, OMA.k _ 98009, OMA.k _ 98639,
    OMA.k _ 99257, OMA.k _ 99989, OMA.k _ 100517, OMA.k _ 101159, OMA.k _ 101837, OMA.k _ 102407,
    OMA.k _ 103067, OMA.k _ 103811, OMA.k _ 104381, OMA.k _ 105227, OMA.k _ 105767, OMA.k _ 106277,
    OMA.k _ 106961, OMA.k _ 107717, OMA.k _ 108287, OMA.k _ 108947, OMA.k _ 109619, OMA.k _ 110321,
    OMA.k _ 110921, OMA.k _ 111731, OMA.k _ 112247, OMA.k _ 112919, OMA.k _ 113621, OMA.k _ 114599,
    OMA.k _ 115019, OMA.k _ 115601, OMA.k _ 116531, OMA.k _ 117041, OMA.k _ 117671, OMA.k _ 118409,
    OMA.k _ 119087, OMA.k _ 119771, OMA.k _ 120689, OMA.k _ 121169, OMA.k _ 121949, OMA.k _ 122501,
    OMA.k _ 123377, OMA.k _ 124121, OMA.k _ 124769, OMA.k _ 125507, OMA.k _ 126227, OMA.k _ 126857,
    OMA.k _ 127607, OMA.k _ 128201, OMA.k _ 128939, OMA.k _ 129629, OMA.k _ 130367, OMA.k _ 131111,
    OMA.k _ 131777, OMA.k _ 132527, OMA.k _ 133277, OMA.k _ 133979, OMA.k _ 134837, OMA.k _ 135431,
    OMA.k _ 136397, OMA.k _ 136949, OMA.k _ 137867, OMA.k _ 138401, OMA.k _ 139199, OMA.k _ 139967,
    OMA.k _ 140627, OMA.k _ 141497, OMA.k _ 142157, OMA.k _ 142979, OMA.k _ 143651, OMA.k _ 144407,
    OMA.k _ 145511, OMA.k _ 145931, OMA.k _ 146891, OMA.k _ 147671, OMA.k _ 148301, OMA.k _ 149057,
    OMA.k _ 149837, OMA.k _ 150587, OMA.k _ 151337, OMA.k _ 152417, OMA.k _ 152897, OMA.k _ 153887,
    OMA.k _ 154571, OMA.k _ 155381, OMA.k _ 156059, OMA.k _ 156899, OMA.k _ 157637, OMA.k _ 158747,
    OMA.k _ 159347, OMA.k _ 160031]
