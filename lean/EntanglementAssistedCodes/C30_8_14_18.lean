import EntanglementAssistedCodes.Basic
import EntanglementAssistedCodes.Split
/-
An entanglement-assisted qubit code [[30,8,14;18]]. Qubits 0 to 29 go through the channel;
qubits 30 to 47 are the receiver's halves of 18 ebits. The generators come from this matrix over
GF(4), with 2 = w and 3 = w^2: rows h_i give generator 2 i, and w h_i gives generator 2 i + 1.
  100000000000000000000103310320
  010000000000000000000011012121
  001000000000000000000333113023
  000100000000000000001111101111
  000010000000000000001310113212
  000001000000000000002112313311
  000000100000000000001330013320
  000000010000000000002312010103
  000000001000000000001121212201
  000000000100000000002001210222
  000000000010000000003032310323
  000000000001000000000300311313
  000000000000100000003023313010
  000000000000010000003330310012
  000000000000001000003130112103
  000000000000000100001132313122
  000000000000000010000321310101
  000000000000000001002323012221
  000000000000000000100033010113
  000000000000000000010133111301
Written by tools/eaqecc/lean_cert.py.
-/
namespace EaCodes.C30_8_14_18

def gens : List Pauli :=
  [(1268776961, 427819008), (427819008, 1377828865), (2864709634, 335544320), (4630511616, 1052770306),
   (2816475140, 5182062592), (887095296, 2466250756), (9629073416, 0), (25769803776, 1039138824),
   (56227790864, 5035261952), (80197189632, 3142582288), (3210739744, 13112442880), (227540992, 20181942304),
   (195663233088, 12287213568), (78859206656, 162438053952), (10374611072, 35981885440), (61751689216, 103260618880),
   (329146958080, 35655778304), (117260156928, 379835121920), (590599946752, 255434162176), (180272234496, 777314632192),
   (2063384708096, 667763605504), (2858196926464, 500674069504), (438071986176, 2410166616064), (221880778752, 1412339599360),
   (4505816010752, 1835122294784), (690513510400, 8507562659840), (16862367719424, 5169554128896), (6243295952896, 9814839140352),
   (33847218552832, 10965660729344), (48276041629696, 7905141080064), (33993851437056, 12954523140096), (48237679476736, 6839646322688),
   (22219671535616, 46981596577792), (9497269501952, 32528652107776), (107075189473280, 67979080368128), (227425446264832, 52422195150848),
   (29514927439872, 83984339959808), (52212319387648, 145841419714560), (111665658462208, 104119817732096), (262395805040640, 203600360374272)]
def gen (i : Nat) : Pauli := gens.getD i (0, 0)

def cxs : List Pauli :=
  [(164856, 161440), (573737, 207060), (201146, 1045828), (100266, 955557),
   (541468, 114465), (1048567, 0), (674058, 184694), (508826, 659313),
   (441983, 165447), (762682, 323220)]
def czs : List Pauli :=
  [(161440, 62808), (207060, 780797), (1045828, 845054), (955557, 987919),
   (114465, 654397), (0, 1048567), (184694, 563324), (659313, 904427),
   (165447, 276536), (323220, 1002926)]
def CX (j : Nat) : Pauli := cxs.getD j (0, 0)
def CZ (j : Nat) : Pauli := czs.getD j (0, 0)

/-- Products of the generators that are X or Z on each of the last 20 channel qubits. -/
def masks : List (Nat × Nat) :=
  [(1376, 314), (314, 1114), (2851, 147), (147, 2992),
   (4995, 711), (711, 4420), (8628, 132), (132, 8496),
   (16545, 542), (542, 17087), (33041, 102), (102, 33143),
   (66546, 679), (679, 65877), (131999, 210), (210, 131917),
   (262924, 898), (898, 262286), (524886, 654), (654, 524504),
   (549, 197), (197, 736), (498, 1013), (1013, 519),
   (908, 889), (889, 245), (589, 983), (983, 410),
   (333, 1007), (1007, 674), (772, 747), (747, 495),
   (590, 18), (18, 604), (470, 939), (939, 637),
   (122, 946), (946, 968), (177, 122), (122, 203)]
def mask (i : Nat) : Nat × Nat := masks.getD i (0, 0)
def cxs' : List Pauli :=
  [(694512, 195654), (583985, 1041399), (236020, 28284), (1024913, 709137),
   (209531, 866451), (185402, 972897), (1021669, 588964), (849682, 454606),
   (303342, 424193), (478354, 457556)]
def czs' : List Pauli :=
  [(195654, 550070), (1041399, 461510), (28284, 259976), (709137, 356736),
   (866451, 920296), (972897, 789595), (588964, 485953), (454606, 661724),
   (424193, 186863), (457556, 112582)]
def CX' (j : Nat) : Pauli := cxs'.getD j (0, 0)
def CZ' (j : Nat) : Pauli := czs'.getD j (0, 0)

def us : List (Nat × Nat) :=
  [(1, 0), (2, 0), (0, 2), (8, 0),
   (8, 8), (30, 10), (10, 20), (112, 5),
   (413, 2), (548, 254), (1803, 672), (672, 1451),
   (4287, 2875), (16375, 5506), (31700, 15275), (15275, 16511),
   (227297, 85557), (145876, 227297)]
def vs : List (Nat × Nat) :=
  [(0, 1), (0, 4), (6, 0), (36, 0),
   (0, 36), (137, 1), (150, 131), (5, 117),
   (2, 415), (254, 730), (251, 2440), (2419, 251),
   (2875, 7044), (5506, 10869), (9094, 77691), (96041, 6189),
   (285609, 7035), (7035, 278738)]
/-- Products of generators whose channel parts form 18 anticommuting pairs. -/
def U (k : Nat) : Pauli := prod gen 20 (us.getD k (0, 0)).1 (us.getD k (0, 0)).2
def V (k : Nat) : Pauli := prod gen 20 (vs.getD k (0, 0)).1 (vs.getD k (0, 0)).2

def logical : Pauli := (671899808, 975333)

theorem size : gens.length = 40 ∧ 30 + 18 - 40 = 8 := by decide +kernel
theorem small : allBelow 40 (fun i => decide ((gen i).1 < 2 ^ 48) &&
    decide ((gen i).2 < 2 ^ 48)) = true := by decide +kernel
theorem systematic : systematicB 20 gen = true := by decide +kernel
theorem columns : colsB 20 10 (fun i => tail 20 (gen i)) CX CZ = true := by decide +kernel
theorem systematic' : systematicB 20
    (fun i => tail 10 (prod gen 20 (mask i).1 (mask i).2)) = true := by decide +kernel
theorem columns' : colsB 20 10 (fun i => prod gen 20 (mask i).1 (mask i).2) CX' CZ' = true := by
  decide +kernel
theorem commute_check : commuteB 48 40 gen = true := by decide +kernel
theorem ebits_check : pairsB 30 18 U V = true := by decide +kernel
theorem search_000 : go 20 14 7 CX CZ 7 3 0 0 0 = true := by decide +kernel
theorem search_001 : go 20 14 7 CX CZ 7 3 201146 1045828 1 = true := by decide +kernel
theorem search_002 : go 20 14 7 CX CZ 7 3 1045828 845054 1 = true := by decide +kernel
theorem search_003 : go 20 14 7 CX CZ 7 3 845054 201146 1 = true := by decide +kernel
theorem search_join_000 : go 20 14 7 CX CZ 8 2 0 0 0 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_000 search_001 search_002 search_003
theorem search_004 : go 20 14 7 CX CZ 7 3 573737 207060 1 = true := by decide +kernel
theorem search_005 : go 20 14 7 CX CZ 7 3 774291 843152 2 = true := by decide +kernel
theorem search_006 : go 20 14 7 CX CZ 7 3 472173 1035306 2 = true := by decide +kernel
theorem search_007 : go 20 14 7 CX CZ 7 3 271831 14702 2 = true := by decide +kernel
theorem search_join_001 : go 20 14 7 CX CZ 8 2 573737 207060 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_004 search_005 search_006 search_007
theorem search_008 : go 20 14 7 CX CZ 7 3 207060 780797 1 = true := by decide +kernel
theorem search_009 : go 20 14 7 CX CZ 7 3 14702 269497 2 = true := by decide +kernel
theorem search_010 : go 20 14 7 CX CZ 7 3 843152 462083 2 = true := by decide +kernel
theorem search_011 : go 20 14 7 CX CZ 7 3 1035306 587847 2 = true := by decide +kernel
theorem search_join_002 : go 20 14 7 CX CZ 8 2 207060 780797 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_008 search_009 search_010 search_011
theorem search_012 : go 20 14 7 CX CZ 7 3 780797 573737 1 = true := by decide +kernel
theorem search_013 : go 20 14 7 CX CZ 7 3 587847 472173 2 = true := by decide +kernel
theorem search_014 : go 20 14 7 CX CZ 7 3 269497 271831 2 = true := by decide +kernel
theorem search_015 : go 20 14 7 CX CZ 7 3 462083 774291 2 = true := by decide +kernel
theorem search_join_003 : go 20 14 7 CX CZ 8 2 780797 573737 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_012 search_013 search_014 search_015
theorem search_join_004 : go 20 14 7 CX CZ 9 1 0 0 0 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_join_000 search_join_001 search_join_002 search_join_003
theorem search_016 : go 20 14 7 CX CZ 7 3 164856 161440 1 = true := by decide +kernel
theorem search_017 : go 20 14 7 CX CZ 7 3 102978 885732 2 = true := by decide +kernel
theorem search_018 : go 20 14 7 CX CZ 7 3 882364 954974 2 = true := by decide +kernel
theorem search_019 : go 20 14 7 CX CZ 7 3 943878 91930 2 = true := by decide +kernel
theorem search_join_005 : go 20 14 7 CX CZ 8 2 164856 161440 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_016 search_017 search_018 search_019
theorem search_020 : go 20 14 7 CX CZ 7 3 672465 89716 2 = true := by decide +kernel
theorem search_021 : go 20 14 7 CX CZ 7 3 611179 961328 3 = true := by decide +kernel
theorem search_022 : go 20 14 7 CX CZ 7 3 374677 899722 3 = true := by decide +kernel
theorem search_023 : go 20 14 7 CX CZ 7 3 435759 151502 3 = true := by decide +kernel
theorem search_join_006 : go 20 14 7 CX CZ 8 2 672465 89716 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_020 search_021 search_022 search_023
theorem search_024 : go 20 14 7 CX CZ 7 3 109356 630621 2 = true := by decide +kernel
theorem search_025 : go 20 14 7 CX CZ 7 3 178838 420377 3 = true := by decide +kernel
theorem search_026 : go 20 14 7 CX CZ 7 3 941672 359331 3 = true := by decide +kernel
theorem search_027 : go 20 14 7 CX CZ 7 3 872402 691943 3 = true := by decide +kernel
theorem search_join_007 : go 20 14 7 CX CZ 8 2 109356 630621 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_024 search_025 search_026 search_027
theorem search_028 : go 20 14 7 CX CZ 7 3 616965 702345 2 = true := by decide +kernel
theorem search_029 : go 20 14 7 CX CZ 7 3 687039 344781 3 = true := by decide +kernel
theorem search_030 : go 20 14 7 CX CZ 7 3 433985 414583 3 = true := by decide +kernel
theorem search_031 : go 20 14 7 CX CZ 7 3 364283 632371 3 = true := by decide +kernel
theorem search_join_008 : go 20 14 7 CX CZ 8 2 616965 702345 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_028 search_029 search_030 search_031
theorem search_join_009 : go 20 14 7 CX CZ 9 1 164856 161440 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_join_005 search_join_006 search_join_007 search_join_008
theorem search_032 : go 20 14 7 CX CZ 7 3 161440 62808 1 = true := by decide +kernel
theorem search_033 : go 20 14 7 CX CZ 7 3 91930 983068 2 = true := by decide +kernel
theorem search_034 : go 20 14 7 CX CZ 7 3 885732 790950 2 = true := by decide +kernel
theorem search_035 : go 20 14 7 CX CZ 7 3 954974 255202 2 = true := by decide +kernel
theorem search_join_010 : go 20 14 7 CX CZ 8 2 161440 62808 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_032 search_033 search_034 search_035
theorem search_036 : go 20 14 7 CX CZ 7 3 702345 253324 2 = true := by decide +kernel
theorem search_037 : go 20 14 7 CX CZ 7 3 632371 796872 3 = true := by decide +kernel
theorem search_038 : go 20 14 7 CX CZ 7 3 344781 997746 3 = true := by decide +kernel
theorem search_039 : go 20 14 7 CX CZ 7 3 414583 52278 3 = true := by decide +kernel
theorem search_join_011 : go 20 14 7 CX CZ 8 2 702345 253324 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_036 search_037 search_038 search_039
theorem search_040 : go 20 14 7 CX CZ 7 3 89716 728229 2 = true := by decide +kernel
theorem search_041 : go 20 14 7 CX CZ 7 3 151502 322017 3 = true := by decide +kernel
theorem search_042 : go 20 14 7 CX CZ 7 3 961328 522331 3 = true := by decide +kernel
theorem search_043 : go 20 14 7 CX CZ 7 3 899722 527647 3 = true := by decide +kernel
theorem search_join_012 : go 20 14 7 CX CZ 8 2 89716 728229 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_040 search_041 search_042 search_043
theorem search_044 : go 20 14 7 CX CZ 7 3 630621 537713 2 = true := by decide +kernel
theorem search_045 : go 20 14 7 CX CZ 7 3 691943 508213 3 = true := by decide +kernel
theorem search_046 : go 20 14 7 CX CZ 7 3 420377 315535 3 = true := by decide +kernel
theorem search_047 : go 20 14 7 CX CZ 7 3 359331 730571 3 = true := by decide +kernel
theorem search_join_013 : go 20 14 7 CX CZ 8 2 630621 537713 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_044 search_045 search_046 search_047
theorem search_join_014 : go 20 14 7 CX CZ 9 1 161440 62808 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_join_010 search_join_011 search_join_012 search_join_013
theorem search_048 : go 20 14 7 CX CZ 7 3 62808 164856 1 = true := by decide +kernel
theorem search_049 : go 20 14 7 CX CZ 7 3 255202 882364 2 = true := by decide +kernel
theorem search_050 : go 20 14 7 CX CZ 7 3 983068 943878 2 = true := by decide +kernel
theorem search_051 : go 20 14 7 CX CZ 7 3 790950 102978 2 = true := by decide +kernel
theorem search_join_015 : go 20 14 7 CX CZ 8 2 62808 164856 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_048 search_049 search_050 search_051
theorem search_052 : go 20 14 7 CX CZ 7 3 537713 109356 2 = true := by decide +kernel
theorem search_053 : go 20 14 7 CX CZ 7 3 730571 941672 3 = true := by decide +kernel
theorem search_054 : go 20 14 7 CX CZ 7 3 508213 872402 3 = true := by decide +kernel
theorem search_055 : go 20 14 7 CX CZ 7 3 315535 178838 3 = true := by decide +kernel
theorem search_join_016 : go 20 14 7 CX CZ 8 2 537713 109356 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_052 search_053 search_054 search_055
theorem search_056 : go 20 14 7 CX CZ 7 3 253324 616965 2 = true := by decide +kernel
theorem search_057 : go 20 14 7 CX CZ 7 3 52278 433985 3 = true := by decide +kernel
theorem search_058 : go 20 14 7 CX CZ 7 3 796872 364283 3 = true := by decide +kernel
theorem search_059 : go 20 14 7 CX CZ 7 3 997746 687039 3 = true := by decide +kernel
theorem search_join_017 : go 20 14 7 CX CZ 8 2 253324 616965 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_056 search_057 search_058 search_059
theorem search_060 : go 20 14 7 CX CZ 7 3 728229 672465 2 = true := by decide +kernel
theorem search_061 : go 20 14 7 CX CZ 7 3 527647 374677 3 = true := by decide +kernel
theorem search_062 : go 20 14 7 CX CZ 7 3 322017 435759 3 = true := by decide +kernel
theorem search_063 : go 20 14 7 CX CZ 7 3 522331 611179 3 = true := by decide +kernel
theorem search_join_018 : go 20 14 7 CX CZ 8 2 728229 672465 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_060 search_061 search_062 search_063
theorem search_join_019 : go 20 14 7 CX CZ 9 1 62808 164856 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_join_015 search_join_016 search_join_017 search_join_018
theorem search : go 20 14 7 CX CZ 10 0 0 0 0 = true :=
  go_step (by decide +kernel) (by decide +kernel) search_join_004 search_join_009 search_join_014 search_join_019
theorem search'_000 : go 20 14 7 CX' CZ' 7 3 0 0 0 = true := by decide +kernel
theorem search'_001 : go 20 14 7 CX' CZ' 7 3 236020 28284 1 = true := by decide +kernel
theorem search'_002 : go 20 14 7 CX' CZ' 7 3 28284 259976 1 = true := by decide +kernel
theorem search'_003 : go 20 14 7 CX' CZ' 7 3 259976 236020 1 = true := by decide +kernel
theorem search'_join_000 : go 20 14 7 CX' CZ' 8 2 0 0 0 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_000 search'_001 search'_002 search'_003
theorem search'_004 : go 20 14 7 CX' CZ' 7 3 583985 1041399 1 = true := by decide +kernel
theorem search'_005 : go 20 14 7 CX' CZ' 7 3 749765 1019275 2 = true := by decide +kernel
theorem search'_006 : go 20 14 7 CX' CZ' 7 3 558925 791679 2 = true := by decide +kernel
theorem search'_007 : go 20 14 7 CX' CZ' 7 3 728761 817667 2 = true := by decide +kernel
theorem search'_join_001 : go 20 14 7 CX' CZ' 8 2 583985 1041399 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_004 search'_005 search'_006 search'_007
theorem search'_008 : go 20 14 7 CX' CZ' 7 3 1041399 461510 1 = true := by decide +kernel
theorem search'_009 : go 20 14 7 CX' CZ' 7 3 817667 484538 2 = true := by decide +kernel
theorem search'_010 : go 20 14 7 CX' CZ' 7 3 1019275 326990 2 = true := by decide +kernel
theorem search'_011 : go 20 14 7 CX' CZ' 7 3 791679 299826 2 = true := by decide +kernel
theorem search'_join_002 : go 20 14 7 CX' CZ' 8 2 1041399 461510 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_008 search'_009 search'_010 search'_011
theorem search'_012 : go 20 14 7 CX' CZ' 7 3 461510 583985 1 = true := by decide +kernel
theorem search'_013 : go 20 14 7 CX' CZ' 7 3 299826 558925 2 = true := by decide +kernel
theorem search'_014 : go 20 14 7 CX' CZ' 7 3 484538 728761 2 = true := by decide +kernel
theorem search'_015 : go 20 14 7 CX' CZ' 7 3 326990 749765 2 = true := by decide +kernel
theorem search'_join_003 : go 20 14 7 CX' CZ' 8 2 461510 583985 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_012 search'_013 search'_014 search'_015
theorem search'_join_004 : go 20 14 7 CX' CZ' 9 1 0 0 0 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_join_000 search'_join_001 search'_join_002 search'_join_003
theorem search'_016 : go 20 14 7 CX' CZ' 7 3 694512 195654 1 = true := by decide +kernel
theorem search'_017 : go 20 14 7 CX' CZ' 7 3 590084 168506 2 = true := by decide +kernel
theorem search'_018 : go 20 14 7 CX' CZ' 7 3 718476 68558 2 = true := by decide +kernel
theorem search'_019 : go 20 14 7 CX' CZ' 7 3 618360 91570 2 = true := by decide +kernel
theorem search'_join_005 : go 20 14 7 CX' CZ' 8 2 694512 195654 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_016 search'_017 search'_018 search'_019
theorem search'_020 : go 20 14 7 CX' CZ' 7 3 160193 860081 2 = true := by decide +kernel
theorem search'_021 : go 20 14 7 CX' CZ' 7 3 124981 881101 3 = true := by decide +kernel
theorem search'_022 : go 20 14 7 CX' CZ' 7 3 139197 976953 3 = true := by decide +kernel
theorem search'_023 : go 20 14 7 CX' CZ' 7 3 99913 951877 3 = true := by decide +kernel
theorem search'_join_006 : go 20 14 7 CX' CZ' 8 2 160193 860081 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_020 search'_021 search'_022 search'_023
theorem search'_024 : go 20 14 7 CX' CZ' 7 3 359175 390784 2 = true := by decide +kernel
theorem search'_025 : go 20 14 7 CX' CZ' 7 3 451315 366844 3 = true := by decide +kernel
theorem search'_026 : go 20 14 7 CX' CZ' 7 3 333179 393480 3 = true := by decide +kernel
theorem search'_027 : go 20 14 7 CX' CZ' 7 3 429199 421748 3 = true := by decide +kernel
theorem search'_join_007 : go 20 14 7 CX' CZ' 8 2 359175 390784 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_024 search'_025 search'_026 search'_027
theorem search'_028 : go 20 14 7 CX' CZ' 7 3 889398 660855 2 = true := by decide +kernel
theorem search'_029 : go 20 14 7 CX' CZ' 7 3 920514 686859 3 = true := by decide +kernel
theorem search'_030 : go 20 14 7 CX' CZ' 7 3 916554 647935 3 = true := by decide +kernel
theorem search'_031 : go 20 14 7 CX' CZ' 7 3 943550 625795 3 = true := by decide +kernel
theorem search'_join_008 : go 20 14 7 CX' CZ' 8 2 889398 660855 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_028 search'_029 search'_030 search'_031
theorem search'_join_009 : go 20 14 7 CX' CZ' 9 1 694512 195654 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_join_005 search'_join_006 search'_join_007 search'_join_008
theorem search'_032 : go 20 14 7 CX' CZ' 7 3 195654 550070 1 = true := by decide +kernel
theorem search'_033 : go 20 14 7 CX' CZ' 7 3 91570 527050 2 = true := by decide +kernel
theorem search'_034 : go 20 14 7 CX' CZ' 7 3 168506 758590 2 = true := by decide +kernel
theorem search'_035 : go 20 14 7 CX' CZ' 7 3 68558 785730 2 = true := by decide +kernel
theorem search'_join_010 : go 20 14 7 CX' CZ' 8 2 195654 550070 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_032 search'_033 search'_034 search'_035
theorem search'_036 : go 20 14 7 CX' CZ' 7 3 660855 493377 2 = true := by decide +kernel
theorem search'_037 : go 20 14 7 CX' CZ' 7 3 625795 518461 3 = true := by decide +kernel
theorem search'_038 : go 20 14 7 CX' CZ' 7 3 686859 291017 3 = true := by decide +kernel
theorem search'_039 : go 20 14 7 CX' CZ' 7 3 647935 270005 3 = true := by decide +kernel
theorem search'_join_011 : go 20 14 7 CX' CZ' 8 2 660855 493377 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_036 search'_037 search'_038 search'_039
theorem search'_040 : go 20 14 7 CX' CZ' 7 3 860081 1011312 2 = true := by decide +kernel
theorem search'_041 : go 20 14 7 CX' CZ' 7 3 951877 983052 3 = true := by decide +kernel
theorem search'_042 : go 20 14 7 CX' CZ' 7 3 881101 825848 3 = true := by decide +kernel
theorem search'_043 : go 20 14 7 CX' CZ' 7 3 976953 849796 3 = true := by decide +kernel
theorem search'_join_012 : go 20 14 7 CX' CZ' 8 2 860081 1011312 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_040 search'_041 search'_042 search'_043
theorem search'_044 : go 20 14 7 CX' CZ' 7 3 390784 36231 2 = true := by decide +kernel
theorem search'_045 : go 20 14 7 CX' CZ' 7 3 421748 58363 3 = true := by decide +kernel
theorem search'_046 : go 20 14 7 CX' CZ' 7 3 366844 227855 3 = true := by decide +kernel
theorem search'_047 : go 20 14 7 CX' CZ' 7 3 393480 201843 3 = true := by decide +kernel
theorem search'_join_013 : go 20 14 7 CX' CZ' 8 2 390784 36231 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_044 search'_045 search'_046 search'_047
theorem search'_join_014 : go 20 14 7 CX' CZ' 9 1 195654 550070 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_join_010 search'_join_011 search'_join_012 search'_join_013
theorem search'_048 : go 20 14 7 CX' CZ' 7 3 550070 694512 1 = true := by decide +kernel
theorem search'_049 : go 20 14 7 CX' CZ' 7 3 785730 718476 2 = true := by decide +kernel
theorem search'_050 : go 20 14 7 CX' CZ' 7 3 527050 618360 2 = true := by decide +kernel
theorem search'_051 : go 20 14 7 CX' CZ' 7 3 758590 590084 2 = true := by decide +kernel
theorem search'_join_015 : go 20 14 7 CX' CZ' 8 2 550070 694512 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_048 search'_049 search'_050 search'_051
theorem search'_052 : go 20 14 7 CX' CZ' 7 3 36231 359175 2 = true := by decide +kernel
theorem search'_053 : go 20 14 7 CX' CZ' 7 3 201843 333179 3 = true := by decide +kernel
theorem search'_054 : go 20 14 7 CX' CZ' 7 3 58363 429199 3 = true := by decide +kernel
theorem search'_055 : go 20 14 7 CX' CZ' 7 3 227855 451315 3 = true := by decide +kernel
theorem search'_join_016 : go 20 14 7 CX' CZ' 8 2 36231 359175 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_052 search'_053 search'_054 search'_055
theorem search'_056 : go 20 14 7 CX' CZ' 7 3 493377 889398 2 = true := by decide +kernel
theorem search'_057 : go 20 14 7 CX' CZ' 7 3 270005 916554 3 = true := by decide +kernel
theorem search'_058 : go 20 14 7 CX' CZ' 7 3 518461 943550 3 = true := by decide +kernel
theorem search'_059 : go 20 14 7 CX' CZ' 7 3 291017 920514 3 = true := by decide +kernel
theorem search'_join_017 : go 20 14 7 CX' CZ' 8 2 493377 889398 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_056 search'_057 search'_058 search'_059
theorem search'_060 : go 20 14 7 CX' CZ' 7 3 1011312 160193 2 = true := by decide +kernel
theorem search'_061 : go 20 14 7 CX' CZ' 7 3 849796 139197 3 = true := by decide +kernel
theorem search'_062 : go 20 14 7 CX' CZ' 7 3 983052 99913 3 = true := by decide +kernel
theorem search'_063 : go 20 14 7 CX' CZ' 7 3 825848 124981 3 = true := by decide +kernel
theorem search'_join_018 : go 20 14 7 CX' CZ' 8 2 1011312 160193 2 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_060 search'_061 search'_062 search'_063
theorem search'_join_019 : go 20 14 7 CX' CZ' 9 1 550070 694512 1 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_join_015 search'_join_016 search'_join_017 search'_join_018
theorem search' : go 20 14 7 CX' CZ' 10 0 0 0 0 = true :=
  go_step (by decide +kernel) (by decide +kernel) search'_join_004 search'_join_009 search'_join_014 search'_join_019
theorem logical_check : commuteWithB 48 40 gen logical = true := by decide +kernel
theorem logical_outside :
    decide (prod gen 20 (logical.1 % 2 ^ 20) (logical.2 % 2 ^ 20) ≠ logical) = true := by
  decide +kernel

/-- The 40 generators commute pairwise on the 48 qubits. -/
theorem commute (i : Nat) (hi : i < 40) (j : Nat) (hj : j < 40) :
    anti 48 (gen i) (gen j) = false := commute_of commute_check i hi j hj

/-- The generators are independent. -/
theorem independent (s t : Nat) (hs : s < 2 ^ 20) (ht : t < 2 ^ 20)
    (h : prod gen 20 s t = (0, 0)) : s = 0 ∧ t = 0 := independent_of systematic s t hs ht h

/-- On the channel qubits the group contains 18 anticommuting pairs, so it needs 18 ebits. -/
theorem ebits (k : Nat) (hk : k < 18) (l : Nat) (hl : l < 18) :
    anti 30 (U k) (V l) = decide (k = l) ∧ anti 30 (U k) (U l) = false ∧
    anti 30 (V k) (V l) = false := pairs_of ebits_check k hk l hl

/-- Every error on the channel qubits, other than the identity, that commutes with all the
generators acts on at least 14 qubits. -/
theorem distance (e : Pauli) (h1 : e.1 < 2 ^ 30) (h2 : e.2 < 2 ^ 30) (hne : e ≠ (0, 0))
    (hcomm : ∀ i, i < 40 → anti 48 e (gen i) = false) : 14 ≤ weight 30 e :=
  distance_of_check 30 18 20 10 14 7 7 gen CX CZ CX' CZ' mask rfl (by decide)
    systematic columns search systematic' columns' search' e h1 h2 hne hcomm

/-- An error on exactly 14 channel qubits commutes with all the generators and is not a product of
them, so the distance is exactly 14. -/
theorem distance_attained : logical.1 < 2 ^ 30 ∧ logical.2 < 2 ^ 30 ∧ weight 30 logical = 14 ∧
    (∀ i, i < 40 → anti 48 logical (gen i) = false) ∧
    (∀ s t, s < 2 ^ 20 → t < 2 ^ 20 → prod gen 20 s t ≠ logical) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun i hi => commute_with_of logical_check i hi,
    fun s t hs ht => outside_of systematic logical_outside s t hs ht⟩

#print axioms commute
#print axioms independent
#print axioms ebits
#print axioms distance
#print axioms distance_attained

end EaCodes.C30_8_14_18
