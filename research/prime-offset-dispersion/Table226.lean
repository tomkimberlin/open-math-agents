import PrimeTable
import QuickPrime

/-! Certified table of the first 1,130 primes, computed in short intervals. -/

namespace PrimeShiftEnergy.Example226

private def primeChunk : ℕ → Array ℕ
  | 0 => #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
  | 1 => #[137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
  | 2 => #[313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
  | 3 => #[509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
  | 4 => #[727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
  | 5 => #[947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163]
  | 6 => #[1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423]
  | 7 => #[1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]
  | 8 => #[1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877]
  | 9 => #[1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129]
  | 10 => #[2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377]
  | 11 => #[2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657]
  | 12 => #[2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861]
  | 13 => #[2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167]
  | 14 => #[3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413]
  | 15 => #[3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671]
  | 16 => #[3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923]
  | 17 => #[3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211]
  | 18 => #[4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481]
  | 19 => #[4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751]
  | 20 => #[4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011]
  | 21 => #[5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309]
  | 22 => #[5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573]
  | 23 => #[5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849]
  | 24 => #[5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]
  | 25 => #[6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379]
  | 26 => #[6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701]
  | 27 => #[6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971]
  | 28 => #[6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253]
  | 29 => #[7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561]
  | 30 => #[7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853]
  | 31 => #[7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161]
  | 32 => #[8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443]
  | 33 => #[8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731]
  | 34 => #[8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011]
  | 35 => #[9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109]
  | _ => #[]

def readPrime (k : ℕ) : ℕ := (primeChunk (k/32))[k%32]!

private def test (k : ℕ) : Prop := quickPrime k = true
private instance : DecidablePred test := fun _ => inferInstanceAs (Decidable (_ = true))

private theorem prefix0 : Nat.count test 0 = 0 := Nat.count_zero _

private theorem block0 : Nat.count (fun k => test (0+k)) 128 = 31 := by decide +kernel
private theorem prefix128 : Nat.count test 128 = 31 := by
  change Nat.count test (0 + 128) = 31
  rw [Nat.count_add, prefix0, block0]

private theorem block128 : Nat.count (fun k => test (128+k)) 128 = 23 := by decide +kernel
private theorem prefix256 : Nat.count test 256 = 54 := by
  change Nat.count test (128 + 128) = 54
  rw [Nat.count_add, prefix128, block128]

private theorem block256 : Nat.count (fun k => test (256+k)) 128 = 22 := by decide +kernel
private theorem prefix384 : Nat.count test 384 = 76 := by
  change Nat.count test (256 + 128) = 76
  rw [Nat.count_add, prefix256, block256]

private theorem block384 : Nat.count (fun k => test (384+k)) 128 = 21 := by decide +kernel
private theorem prefix512 : Nat.count test 512 = 97 := by
  change Nat.count test (384 + 128) = 97
  rw [Nat.count_add, prefix384, block384]

private theorem block512 : Nat.count (fun k => test (512+k)) 128 = 18 := by decide +kernel
private theorem prefix640 : Nat.count test 640 = 115 := by
  change Nat.count test (512 + 128) = 115
  rw [Nat.count_add, prefix512, block512]

private theorem block640 : Nat.count (fun k => test (640+k)) 128 = 20 := by decide +kernel
private theorem prefix768 : Nat.count test 768 = 135 := by
  change Nat.count test (640 + 128) = 135
  rw [Nat.count_add, prefix640, block640]

private theorem block768 : Nat.count (fun k => test (768+k)) 128 = 19 := by decide +kernel
private theorem prefix896 : Nat.count test 896 = 154 := by
  change Nat.count test (768 + 128) = 154
  rw [Nat.count_add, prefix768, block768]

private theorem block896 : Nat.count (fun k => test (896+k)) 128 = 18 := by decide +kernel
private theorem prefix1024 : Nat.count test 1024 = 172 := by
  change Nat.count test (896 + 128) = 172
  rw [Nat.count_add, prefix896, block896]

private theorem block1024 : Nat.count (fun k => test (1024+k)) 128 = 18 := by decide +kernel
private theorem prefix1152 : Nat.count test 1152 = 190 := by
  change Nat.count test (1024 + 128) = 190
  rw [Nat.count_add, prefix1024, block1024]

private theorem block1152 : Nat.count (fun k => test (1152+k)) 128 = 17 := by decide +kernel
private theorem prefix1280 : Nat.count test 1280 = 207 := by
  change Nat.count test (1152 + 128) = 207
  rw [Nat.count_add, prefix1152, block1152]

private theorem block1280 : Nat.count (fun k => test (1280+k)) 128 = 15 := by decide +kernel
private theorem prefix1408 : Nat.count test 1408 = 222 := by
  change Nat.count test (1280 + 128) = 222
  rw [Nat.count_add, prefix1280, block1280]

private theorem block1408 : Nat.count (fun k => test (1408+k)) 128 = 20 := by decide +kernel
private theorem prefix1536 : Nat.count test 1536 = 242 := by
  change Nat.count test (1408 + 128) = 242
  rw [Nat.count_add, prefix1408, block1408]

private theorem block1536 : Nat.count (fun k => test (1536+k)) 128 = 19 := by decide +kernel
private theorem prefix1664 : Nat.count test 1664 = 261 := by
  change Nat.count test (1536 + 128) = 261
  rw [Nat.count_add, prefix1536, block1536]

private theorem block1664 : Nat.count (fun k => test (1664+k)) 128 = 17 := by decide +kernel
private theorem prefix1792 : Nat.count test 1792 = 278 := by
  change Nat.count test (1664 + 128) = 278
  rw [Nat.count_add, prefix1664, block1664]

private theorem block1792 : Nat.count (fun k => test (1792+k)) 128 = 15 := by decide +kernel
private theorem prefix1920 : Nat.count test 1920 = 293 := by
  change Nat.count test (1792 + 128) = 293
  rw [Nat.count_add, prefix1792, block1792]

private theorem block1920 : Nat.count (fun k => test (1920+k)) 128 = 16 := by decide +kernel
private theorem prefix2048 : Nat.count test 2048 = 309 := by
  change Nat.count test (1920 + 128) = 309
  rw [Nat.count_add, prefix1920, block1920]

private theorem block2048 : Nat.count (fun k => test (2048+k)) 128 = 17 := by decide +kernel
private theorem prefix2176 : Nat.count test 2176 = 326 := by
  change Nat.count test (2048 + 128) = 326
  rw [Nat.count_add, prefix2048, block2048]

private theorem block2176 : Nat.count (fun k => test (2176+k)) 128 = 16 := by decide +kernel
private theorem prefix2304 : Nat.count test 2304 = 342 := by
  change Nat.count test (2176 + 128) = 342
  rw [Nat.count_add, prefix2176, block2176]

private theorem block2304 : Nat.count (fun k => test (2304+k)) 128 = 18 := by decide +kernel
private theorem prefix2432 : Nat.count test 2432 = 360 := by
  change Nat.count test (2304 + 128) = 360
  rw [Nat.count_add, prefix2304, block2304]

private theorem block2432 : Nat.count (fun k => test (2432+k)) 128 = 15 := by decide +kernel
private theorem prefix2560 : Nat.count test 2560 = 375 := by
  change Nat.count test (2432 + 128) = 375
  rw [Nat.count_add, prefix2432, block2432]

private theorem block2560 : Nat.count (fun k => test (2560+k)) 128 = 15 := by decide +kernel
private theorem prefix2688 : Nat.count test 2688 = 390 := by
  change Nat.count test (2560 + 128) = 390
  rw [Nat.count_add, prefix2560, block2560]

private theorem block2688 : Nat.count (fun k => test (2688+k)) 128 = 19 := by decide +kernel
private theorem prefix2816 : Nat.count test 2816 = 409 := by
  change Nat.count test (2688 + 128) = 409
  rw [Nat.count_add, prefix2688, block2688]

private theorem block2816 : Nat.count (fun k => test (2816+k)) 128 = 15 := by decide +kernel
private theorem prefix2944 : Nat.count test 2944 = 424 := by
  change Nat.count test (2816 + 128) = 424
  rw [Nat.count_add, prefix2816, block2816]

private theorem block2944 : Nat.count (fun k => test (2944+k)) 128 = 15 := by decide +kernel
private theorem prefix3072 : Nat.count test 3072 = 439 := by
  change Nat.count test (2944 + 128) = 439
  rw [Nat.count_add, prefix2944, block2944]

private theorem block3072 : Nat.count (fun k => test (3072+k)) 128 = 13 := by decide +kernel
private theorem prefix3200 : Nat.count test 3200 = 452 := by
  change Nat.count test (3072 + 128) = 452
  rw [Nat.count_add, prefix3072, block3072]

private theorem block3200 : Nat.count (fun k => test (3200+k)) 128 = 16 := by decide +kernel
private theorem prefix3328 : Nat.count test 3328 = 468 := by
  change Nat.count test (3200 + 128) = 468
  rw [Nat.count_add, prefix3200, block3200]

private theorem block3328 : Nat.count (fun k => test (3328+k)) 128 = 14 := by decide +kernel
private theorem prefix3456 : Nat.count test 3456 = 482 := by
  change Nat.count test (3328 + 128) = 482
  rw [Nat.count_add, prefix3328, block3328]

private theorem block3456 : Nat.count (fun k => test (3456+k)) 128 = 20 := by decide +kernel
private theorem prefix3584 : Nat.count test 3584 = 502 := by
  change Nat.count test (3456 + 128) = 502
  rw [Nat.count_add, prefix3456, block3456]

private theorem block3584 : Nat.count (fun k => test (3584+k)) 128 = 16 := by decide +kernel
private theorem prefix3712 : Nat.count test 3712 = 518 := by
  change Nat.count test (3584 + 128) = 518
  rw [Nat.count_add, prefix3584, block3584]

private theorem block3712 : Nat.count (fun k => test (3712+k)) 128 = 14 := by decide +kernel
private theorem prefix3840 : Nat.count test 3840 = 532 := by
  change Nat.count test (3712 + 128) = 532
  rw [Nat.count_add, prefix3712, block3712]

private theorem block3840 : Nat.count (fun k => test (3840+k)) 128 = 17 := by decide +kernel
private theorem prefix3968 : Nat.count test 3968 = 549 := by
  change Nat.count test (3840 + 128) = 549
  rw [Nat.count_add, prefix3840, block3840]

private theorem block3968 : Nat.count (fun k => test (3968+k)) 128 = 15 := by decide +kernel
private theorem prefix4096 : Nat.count test 4096 = 564 := by
  change Nat.count test (3968 + 128) = 564
  rw [Nat.count_add, prefix3968, block3968]

private theorem block4096 : Nat.count (fun k => test (4096+k)) 128 = 14 := by decide +kernel
private theorem prefix4224 : Nat.count test 4224 = 578 := by
  change Nat.count test (4096 + 128) = 578
  rw [Nat.count_add, prefix4096, block4096]

private theorem block4224 : Nat.count (fun k => test (4224+k)) 128 = 16 := by decide +kernel
private theorem prefix4352 : Nat.count test 4352 = 594 := by
  change Nat.count test (4224 + 128) = 594
  rw [Nat.count_add, prefix4224, block4224]

private theorem block4352 : Nat.count (fun k => test (4352+k)) 128 = 13 := by decide +kernel
private theorem prefix4480 : Nat.count test 4480 = 607 := by
  change Nat.count test (4352 + 128) = 607
  rw [Nat.count_add, prefix4352, block4352]

private theorem block4480 : Nat.count (fun k => test (4480+k)) 128 = 16 := by decide +kernel
private theorem prefix4608 : Nat.count test 4608 = 623 := by
  change Nat.count test (4480 + 128) = 623
  rw [Nat.count_add, prefix4480, block4480]

private theorem block4608 : Nat.count (fun k => test (4608+k)) 128 = 16 := by decide +kernel
private theorem prefix4736 : Nat.count test 4736 = 639 := by
  change Nat.count test (4608 + 128) = 639
  rw [Nat.count_add, prefix4608, block4608]

private theorem block4736 : Nat.count (fun k => test (4736+k)) 128 = 12 := by decide +kernel
private theorem prefix4864 : Nat.count test 4864 = 651 := by
  change Nat.count test (4736 + 128) = 651
  rw [Nat.count_add, prefix4736, block4736]

private theorem block4864 : Nat.count (fun k => test (4864+k)) 128 = 16 := by decide +kernel
private theorem prefix4992 : Nat.count test 4992 = 667 := by
  change Nat.count test (4864 + 128) = 667
  rw [Nat.count_add, prefix4864, block4864]

private theorem block4992 : Nat.count (fun k => test (4992+k)) 128 = 18 := by decide +kernel
private theorem prefix5120 : Nat.count test 5120 = 685 := by
  change Nat.count test (4992 + 128) = 685
  rw [Nat.count_add, prefix4992, block4992]

private theorem block5120 : Nat.count (fun k => test (5120+k)) 128 = 12 := by decide +kernel
private theorem prefix5248 : Nat.count test 5248 = 697 := by
  change Nat.count test (5120 + 128) = 697
  rw [Nat.count_add, prefix5120, block5120]

private theorem block5248 : Nat.count (fun k => test (5248+k)) 128 = 11 := by decide +kernel
private theorem prefix5376 : Nat.count test 5376 = 708 := by
  change Nat.count test (5248 + 128) = 708
  rw [Nat.count_add, prefix5248, block5248]

private theorem block5376 : Nat.count (fun k => test (5376+k)) 128 = 19 := by decide +kernel
private theorem prefix5504 : Nat.count test 5504 = 727 := by
  change Nat.count test (5376 + 128) = 727
  rw [Nat.count_add, prefix5376, block5376]

private theorem block5504 : Nat.count (fun k => test (5504+k)) 128 = 12 := by decide +kernel
private theorem prefix5632 : Nat.count test 5632 = 739 := by
  change Nat.count test (5504 + 128) = 739
  rw [Nat.count_add, prefix5504, block5504]

private theorem block5632 : Nat.count (fun k => test (5632+k)) 128 = 18 := by decide +kernel
private theorem prefix5760 : Nat.count test 5760 = 757 := by
  change Nat.count test (5632 + 128) = 757
  rw [Nat.count_add, prefix5632, block5632]

private theorem block5760 : Nat.count (fun k => test (5760+k)) 128 = 18 := by decide +kernel
private theorem prefix5888 : Nat.count test 5888 = 775 := by
  change Nat.count test (5760 + 128) = 775
  rw [Nat.count_add, prefix5760, block5760]

private theorem block5888 : Nat.count (fun k => test (5888+k)) 128 = 10 := by decide +kernel
private theorem prefix6016 : Nat.count test 6016 = 785 := by
  change Nat.count test (5888 + 128) = 785
  rw [Nat.count_add, prefix5888, block5888]

private theorem block6016 : Nat.count (fun k => test (6016+k)) 128 = 16 := by decide +kernel
private theorem prefix6144 : Nat.count test 6144 = 801 := by
  change Nat.count test (6016 + 128) = 801
  rw [Nat.count_add, prefix6016, block6016]

private theorem block6144 : Nat.count (fun k => test (6144+k)) 128 = 15 := by decide +kernel
private theorem prefix6272 : Nat.count test 6272 = 816 := by
  change Nat.count test (6144 + 128) = 816
  rw [Nat.count_add, prefix6144, block6144]

private theorem block6272 : Nat.count (fun k => test (6272+k)) 128 = 18 := by decide +kernel
private theorem prefix6400 : Nat.count test 6400 = 834 := by
  change Nat.count test (6272 + 128) = 834
  rw [Nat.count_add, prefix6272, block6272]

private theorem block6400 : Nat.count (fun k => test (6400+k)) 128 = 9 := by decide +kernel
private theorem prefix6528 : Nat.count test 6528 = 843 := by
  change Nat.count test (6400 + 128) = 843
  rw [Nat.count_add, prefix6400, block6400]

private theorem block6528 : Nat.count (fun k => test (6528+k)) 128 = 14 := by decide +kernel
private theorem prefix6656 : Nat.count test 6656 = 857 := by
  change Nat.count test (6528 + 128) = 857
  rw [Nat.count_add, prefix6528, block6528]

private theorem block6656 : Nat.count (fun k => test (6656+k)) 128 = 16 := by decide +kernel
private theorem prefix6784 : Nat.count test 6784 = 873 := by
  change Nat.count test (6656 + 128) = 873
  rw [Nat.count_add, prefix6656, block6656]

private theorem block6784 : Nat.count (fun k => test (6784+k)) 128 = 16 := by decide +kernel
private theorem prefix6912 : Nat.count test 6912 = 889 := by
  change Nat.count test (6784 + 128) = 889
  rw [Nat.count_add, prefix6784, block6784]

private theorem block6912 : Nat.count (fun k => test (6912+k)) 128 = 16 := by decide +kernel
private theorem prefix7040 : Nat.count test 7040 = 905 := by
  change Nat.count test (6912 + 128) = 905
  rw [Nat.count_add, prefix6912, block6912]

private theorem block7040 : Nat.count (fun k => test (7040+k)) 128 = 11 := by decide +kernel
private theorem prefix7168 : Nat.count test 7168 = 916 := by
  change Nat.count test (7040 + 128) = 916
  rw [Nat.count_add, prefix7040, block7040]

private theorem block7168 : Nat.count (fun k => test (7168+k)) 128 = 13 := by decide +kernel
private theorem prefix7296 : Nat.count test 7296 = 929 := by
  change Nat.count test (7168 + 128) = 929
  rw [Nat.count_add, prefix7168, block7168]

private theorem block7296 : Nat.count (fun k => test (7296+k)) 128 = 12 := by decide +kernel
private theorem prefix7424 : Nat.count test 7424 = 941 := by
  change Nat.count test (7296 + 128) = 941
  rw [Nat.count_add, prefix7296, block7296]

private theorem block7424 : Nat.count (fun k => test (7424+k)) 128 = 17 := by decide +kernel
private theorem prefix7552 : Nat.count test 7552 = 958 := by
  change Nat.count test (7424 + 128) = 958
  rw [Nat.count_add, prefix7424, block7424]

private theorem block7552 : Nat.count (fun k => test (7552+k)) 128 = 15 := by decide +kernel
private theorem prefix7680 : Nat.count test 7680 = 973 := by
  change Nat.count test (7552 + 128) = 973
  rw [Nat.count_add, prefix7552, block7552]

private theorem block7680 : Nat.count (fun k => test (7680+k)) 128 = 14 := by decide +kernel
private theorem prefix7808 : Nat.count test 7808 = 987 := by
  change Nat.count test (7680 + 128) = 987
  rw [Nat.count_add, prefix7680, block7680]

private theorem block7808 : Nat.count (fun k => test (7808+k)) 128 = 15 := by decide +kernel
private theorem prefix7936 : Nat.count test 7936 = 1002 := by
  change Nat.count test (7808 + 128) = 1002
  rw [Nat.count_add, prefix7808, block7808]

private theorem block7936 : Nat.count (fun k => test (7936+k)) 128 = 11 := by decide +kernel
private theorem prefix8064 : Nat.count test 8064 = 1013 := by
  change Nat.count test (7936 + 128) = 1013
  rw [Nat.count_add, prefix7936, block7936]

private theorem block8064 : Nat.count (fun k => test (8064+k)) 128 = 15 := by decide +kernel
private theorem prefix8192 : Nat.count test 8192 = 1028 := by
  change Nat.count test (8064 + 128) = 1028
  rw [Nat.count_add, prefix8064, block8064]

private theorem block8192 : Nat.count (fun k => test (8192+k)) 128 = 16 := by decide +kernel
private theorem prefix8320 : Nat.count test 8320 = 1044 := by
  change Nat.count test (8192 + 128) = 1044
  rw [Nat.count_add, prefix8192, block8192]

private theorem block8320 : Nat.count (fun k => test (8320+k)) 128 = 13 := by decide +kernel
private theorem prefix8448 : Nat.count test 8448 = 1057 := by
  change Nat.count test (8320 + 128) = 1057
  rw [Nat.count_add, prefix8320, block8320]

private theorem block8448 : Nat.count (fun k => test (8448+k)) 128 = 11 := by decide +kernel
private theorem prefix8576 : Nat.count test 8576 = 1068 := by
  change Nat.count test (8448 + 128) = 1068
  rw [Nat.count_add, prefix8448, block8448]

private theorem block8576 : Nat.count (fun k => test (8576+k)) 128 = 16 := by decide +kernel
private theorem prefix8704 : Nat.count test 8704 = 1084 := by
  change Nat.count test (8576 + 128) = 1084
  rw [Nat.count_add, prefix8576, block8576]

private theorem block8704 : Nat.count (fun k => test (8704+k)) 128 = 16 := by decide +kernel
private theorem prefix8832 : Nat.count test 8832 = 1100 := by
  change Nat.count test (8704 + 128) = 1100
  rw [Nat.count_add, prefix8704, block8704]

private theorem block8832 : Nat.count (fun k => test (8832+k)) 128 = 13 := by decide +kernel
private theorem prefix8960 : Nat.count test 8960 = 1113 := by
  change Nat.count test (8832 + 128) = 1113
  rw [Nat.count_add, prefix8832, block8832]

private theorem block8960 : Nat.count (fun k => test (8960+k)) 128 = 14 := by decide +kernel
private theorem prefix9088 : Nat.count test 9088 = 1127 := by
  change Nat.count test (8960 + 128) = 1127
  rw [Nat.count_add, prefix8960, block8960]

private theorem block9088 : Nat.count (fun k => test (9088+k)) 22 = 3 := by decide +kernel
private theorem prefix9110 : Nat.count test 9110 = 1130 := by
  change Nat.count test (9088 + 22) = 1130
  rw [Nat.count_add, prefix9088, block9088]

private theorem all_count : ((Finset.range 9110).filter Nat.Prime).card = 1130 := by
  have e : (Finset.range 9110).filter Nat.Prime = (Finset.range 9110).filter test :=
    Finset.filter_congr fun k _ => (quickPrime_iff k).symm
  rw [e,← Nat.count_eq_card_filter_range,prefix9110]

private theorem local0 : ∀ j : Fin 32,
    quickPrime (readPrime (0+j.val)) = true ∧ readPrime (0+j.val) < 9110 ∧
    (0+j.val+1 < 1130 → readPrime (0+j.val) < readPrime (0+j.val+1)) := by
  decide +kernel

private theorem local32 : ∀ j : Fin 32,
    quickPrime (readPrime (32+j.val)) = true ∧ readPrime (32+j.val) < 9110 ∧
    (32+j.val+1 < 1130 → readPrime (32+j.val) < readPrime (32+j.val+1)) := by
  decide +kernel

private theorem local64 : ∀ j : Fin 32,
    quickPrime (readPrime (64+j.val)) = true ∧ readPrime (64+j.val) < 9110 ∧
    (64+j.val+1 < 1130 → readPrime (64+j.val) < readPrime (64+j.val+1)) := by
  decide +kernel

private theorem local96 : ∀ j : Fin 32,
    quickPrime (readPrime (96+j.val)) = true ∧ readPrime (96+j.val) < 9110 ∧
    (96+j.val+1 < 1130 → readPrime (96+j.val) < readPrime (96+j.val+1)) := by
  decide +kernel

private theorem local128 : ∀ j : Fin 32,
    quickPrime (readPrime (128+j.val)) = true ∧ readPrime (128+j.val) < 9110 ∧
    (128+j.val+1 < 1130 → readPrime (128+j.val) < readPrime (128+j.val+1)) := by
  decide +kernel

private theorem local160 : ∀ j : Fin 32,
    quickPrime (readPrime (160+j.val)) = true ∧ readPrime (160+j.val) < 9110 ∧
    (160+j.val+1 < 1130 → readPrime (160+j.val) < readPrime (160+j.val+1)) := by
  decide +kernel

private theorem local192 : ∀ j : Fin 32,
    quickPrime (readPrime (192+j.val)) = true ∧ readPrime (192+j.val) < 9110 ∧
    (192+j.val+1 < 1130 → readPrime (192+j.val) < readPrime (192+j.val+1)) := by
  decide +kernel

private theorem local224 : ∀ j : Fin 32,
    quickPrime (readPrime (224+j.val)) = true ∧ readPrime (224+j.val) < 9110 ∧
    (224+j.val+1 < 1130 → readPrime (224+j.val) < readPrime (224+j.val+1)) := by
  decide +kernel

private theorem local256 : ∀ j : Fin 32,
    quickPrime (readPrime (256+j.val)) = true ∧ readPrime (256+j.val) < 9110 ∧
    (256+j.val+1 < 1130 → readPrime (256+j.val) < readPrime (256+j.val+1)) := by
  decide +kernel

private theorem local288 : ∀ j : Fin 32,
    quickPrime (readPrime (288+j.val)) = true ∧ readPrime (288+j.val) < 9110 ∧
    (288+j.val+1 < 1130 → readPrime (288+j.val) < readPrime (288+j.val+1)) := by
  decide +kernel

private theorem local320 : ∀ j : Fin 32,
    quickPrime (readPrime (320+j.val)) = true ∧ readPrime (320+j.val) < 9110 ∧
    (320+j.val+1 < 1130 → readPrime (320+j.val) < readPrime (320+j.val+1)) := by
  decide +kernel

private theorem local352 : ∀ j : Fin 32,
    quickPrime (readPrime (352+j.val)) = true ∧ readPrime (352+j.val) < 9110 ∧
    (352+j.val+1 < 1130 → readPrime (352+j.val) < readPrime (352+j.val+1)) := by
  decide +kernel

private theorem local384 : ∀ j : Fin 32,
    quickPrime (readPrime (384+j.val)) = true ∧ readPrime (384+j.val) < 9110 ∧
    (384+j.val+1 < 1130 → readPrime (384+j.val) < readPrime (384+j.val+1)) := by
  decide +kernel

private theorem local416 : ∀ j : Fin 32,
    quickPrime (readPrime (416+j.val)) = true ∧ readPrime (416+j.val) < 9110 ∧
    (416+j.val+1 < 1130 → readPrime (416+j.val) < readPrime (416+j.val+1)) := by
  decide +kernel

private theorem local448 : ∀ j : Fin 32,
    quickPrime (readPrime (448+j.val)) = true ∧ readPrime (448+j.val) < 9110 ∧
    (448+j.val+1 < 1130 → readPrime (448+j.val) < readPrime (448+j.val+1)) := by
  decide +kernel

private theorem local480 : ∀ j : Fin 32,
    quickPrime (readPrime (480+j.val)) = true ∧ readPrime (480+j.val) < 9110 ∧
    (480+j.val+1 < 1130 → readPrime (480+j.val) < readPrime (480+j.val+1)) := by
  decide +kernel

private theorem local512 : ∀ j : Fin 32,
    quickPrime (readPrime (512+j.val)) = true ∧ readPrime (512+j.val) < 9110 ∧
    (512+j.val+1 < 1130 → readPrime (512+j.val) < readPrime (512+j.val+1)) := by
  decide +kernel

private theorem local544 : ∀ j : Fin 32,
    quickPrime (readPrime (544+j.val)) = true ∧ readPrime (544+j.val) < 9110 ∧
    (544+j.val+1 < 1130 → readPrime (544+j.val) < readPrime (544+j.val+1)) := by
  decide +kernel

private theorem local576 : ∀ j : Fin 32,
    quickPrime (readPrime (576+j.val)) = true ∧ readPrime (576+j.val) < 9110 ∧
    (576+j.val+1 < 1130 → readPrime (576+j.val) < readPrime (576+j.val+1)) := by
  decide +kernel

private theorem local608 : ∀ j : Fin 32,
    quickPrime (readPrime (608+j.val)) = true ∧ readPrime (608+j.val) < 9110 ∧
    (608+j.val+1 < 1130 → readPrime (608+j.val) < readPrime (608+j.val+1)) := by
  decide +kernel

private theorem local640 : ∀ j : Fin 32,
    quickPrime (readPrime (640+j.val)) = true ∧ readPrime (640+j.val) < 9110 ∧
    (640+j.val+1 < 1130 → readPrime (640+j.val) < readPrime (640+j.val+1)) := by
  decide +kernel

private theorem local672 : ∀ j : Fin 32,
    quickPrime (readPrime (672+j.val)) = true ∧ readPrime (672+j.val) < 9110 ∧
    (672+j.val+1 < 1130 → readPrime (672+j.val) < readPrime (672+j.val+1)) := by
  decide +kernel

private theorem local704 : ∀ j : Fin 32,
    quickPrime (readPrime (704+j.val)) = true ∧ readPrime (704+j.val) < 9110 ∧
    (704+j.val+1 < 1130 → readPrime (704+j.val) < readPrime (704+j.val+1)) := by
  decide +kernel

private theorem local736 : ∀ j : Fin 32,
    quickPrime (readPrime (736+j.val)) = true ∧ readPrime (736+j.val) < 9110 ∧
    (736+j.val+1 < 1130 → readPrime (736+j.val) < readPrime (736+j.val+1)) := by
  decide +kernel

private theorem local768 : ∀ j : Fin 32,
    quickPrime (readPrime (768+j.val)) = true ∧ readPrime (768+j.val) < 9110 ∧
    (768+j.val+1 < 1130 → readPrime (768+j.val) < readPrime (768+j.val+1)) := by
  decide +kernel

private theorem local800 : ∀ j : Fin 32,
    quickPrime (readPrime (800+j.val)) = true ∧ readPrime (800+j.val) < 9110 ∧
    (800+j.val+1 < 1130 → readPrime (800+j.val) < readPrime (800+j.val+1)) := by
  decide +kernel

private theorem local832 : ∀ j : Fin 32,
    quickPrime (readPrime (832+j.val)) = true ∧ readPrime (832+j.val) < 9110 ∧
    (832+j.val+1 < 1130 → readPrime (832+j.val) < readPrime (832+j.val+1)) := by
  decide +kernel

private theorem local864 : ∀ j : Fin 32,
    quickPrime (readPrime (864+j.val)) = true ∧ readPrime (864+j.val) < 9110 ∧
    (864+j.val+1 < 1130 → readPrime (864+j.val) < readPrime (864+j.val+1)) := by
  decide +kernel

private theorem local896 : ∀ j : Fin 32,
    quickPrime (readPrime (896+j.val)) = true ∧ readPrime (896+j.val) < 9110 ∧
    (896+j.val+1 < 1130 → readPrime (896+j.val) < readPrime (896+j.val+1)) := by
  decide +kernel

private theorem local928 : ∀ j : Fin 32,
    quickPrime (readPrime (928+j.val)) = true ∧ readPrime (928+j.val) < 9110 ∧
    (928+j.val+1 < 1130 → readPrime (928+j.val) < readPrime (928+j.val+1)) := by
  decide +kernel

private theorem local960 : ∀ j : Fin 32,
    quickPrime (readPrime (960+j.val)) = true ∧ readPrime (960+j.val) < 9110 ∧
    (960+j.val+1 < 1130 → readPrime (960+j.val) < readPrime (960+j.val+1)) := by
  decide +kernel

private theorem local992 : ∀ j : Fin 32,
    quickPrime (readPrime (992+j.val)) = true ∧ readPrime (992+j.val) < 9110 ∧
    (992+j.val+1 < 1130 → readPrime (992+j.val) < readPrime (992+j.val+1)) := by
  decide +kernel

private theorem local1024 : ∀ j : Fin 32,
    quickPrime (readPrime (1024+j.val)) = true ∧ readPrime (1024+j.val) < 9110 ∧
    (1024+j.val+1 < 1130 → readPrime (1024+j.val) < readPrime (1024+j.val+1)) := by
  decide +kernel

private theorem local1056 : ∀ j : Fin 32,
    quickPrime (readPrime (1056+j.val)) = true ∧ readPrime (1056+j.val) < 9110 ∧
    (1056+j.val+1 < 1130 → readPrime (1056+j.val) < readPrime (1056+j.val+1)) := by
  decide +kernel

private theorem local1088 : ∀ j : Fin 32,
    quickPrime (readPrime (1088+j.val)) = true ∧ readPrime (1088+j.val) < 9110 ∧
    (1088+j.val+1 < 1130 → readPrime (1088+j.val) < readPrime (1088+j.val+1)) := by
  decide +kernel

private theorem local1120 : ∀ j : Fin 10,
    quickPrime (readPrime (1120+j.val)) = true ∧ readPrime (1120+j.val) < 9110 ∧
    (1120+j.val+1 < 1130 → readPrime (1120+j.val) < readPrime (1120+j.val+1)) := by
  decide +kernel

private def verified (k : ℕ) : Prop := quickPrime (readPrime k) = true ∧ readPrime k < 9110 ∧
  (k+1 < 1130 → readPrime k < readPrime (k+1))

private theorem verified_block (q : Fin 36) (r : ℕ) (hr : r < 32) (hb : 32*q.val+r < 1130) :
    verified (32*q.val+r) := by
  fin_cases q
  · exact local0 ⟨r,by exact hr⟩
  · exact local32 ⟨r,by exact hr⟩
  · exact local64 ⟨r,by exact hr⟩
  · exact local96 ⟨r,by exact hr⟩
  · exact local128 ⟨r,by exact hr⟩
  · exact local160 ⟨r,by exact hr⟩
  · exact local192 ⟨r,by exact hr⟩
  · exact local224 ⟨r,by exact hr⟩
  · exact local256 ⟨r,by exact hr⟩
  · exact local288 ⟨r,by exact hr⟩
  · exact local320 ⟨r,by exact hr⟩
  · exact local352 ⟨r,by exact hr⟩
  · exact local384 ⟨r,by exact hr⟩
  · exact local416 ⟨r,by exact hr⟩
  · exact local448 ⟨r,by exact hr⟩
  · exact local480 ⟨r,by exact hr⟩
  · exact local512 ⟨r,by exact hr⟩
  · exact local544 ⟨r,by exact hr⟩
  · exact local576 ⟨r,by exact hr⟩
  · exact local608 ⟨r,by exact hr⟩
  · exact local640 ⟨r,by exact hr⟩
  · exact local672 ⟨r,by exact hr⟩
  · exact local704 ⟨r,by exact hr⟩
  · exact local736 ⟨r,by exact hr⟩
  · exact local768 ⟨r,by exact hr⟩
  · exact local800 ⟨r,by exact hr⟩
  · exact local832 ⟨r,by exact hr⟩
  · exact local864 ⟨r,by exact hr⟩
  · exact local896 ⟨r,by exact hr⟩
  · exact local928 ⟨r,by exact hr⟩
  · exact local960 ⟨r,by exact hr⟩
  · exact local992 ⟨r,by exact hr⟩
  · exact local1024 ⟨r,by exact hr⟩
  · exact local1056 ⟨r,by exact hr⟩
  · exact local1088 ⟨r,by exact hr⟩
  · exact local1120 ⟨r,by change 1120+r<1130 at hb; omega⟩

private theorem all_verified (k : ℕ) (hk : k < 1130) : verified k := by
  have hq : k/32 < 36 := by omega
  have he : 32*(k/32)+k%32 = k := by omega
  have hb : 32*(k/32)+k%32 < 1130 := he.le.trans_lt hk
  exact he ▸ verified_block ⟨k/32,hq⟩ (k%32) (Nat.mod_lt _ (by omega)) hb

theorem table_correct (k : ℕ) (hk : k < 1130) : Nat.nth Nat.Prime k = readPrime k := by
  let tab : Fin 1130 → ℕ := fun i => readPrime i
  have hs : StrictMono tab := Fin.strictMono_iff_lt_succ.mpr (fun i =>
    (all_verified i.val (by omega)).2.2 (by omega))
  have hp (i : Fin 1130) : (tab i).Prime ∧ tab i < 9110 :=
    ⟨(quickPrime_iff _).mp (all_verified i.val i.isLt).1,(all_verified i.val i.isLt).2.1⟩
  exact nth_of_table hs hp all_count ⟨k,hk⟩

end PrimeShiftEnergy.Example226
