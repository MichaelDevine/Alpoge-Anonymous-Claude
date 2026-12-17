import Proofs.General.AuxLemmas1000
import Proofs.General.AuxLemmas967
import Proofs.Finset.ExpFinsetCoeff

namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_5167.E.AuxNs6786
open aux_sym_4157 (aux_sym_8097)

def signsExplicitInternal (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

namespace AuxNs2861
section
variable {y h c c' a n d t k H D : ℕ}

theorem aux_eq_lem_13682 (h x : ℕ) : aux_sym_8097 (h + 1) x = aux_sym_8097 h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [aux_sym_8097, ih, aux_sym_8097]

theorem aux_lem_30414 (ha : AuxNs1162 (h + 1) y c a) : AuxNs1162 h (2 ^ (y + c)) 0 a := by
  rwa [AuxNs1162, add_zero, ← aux_eq_lem_13682]

theorem aux_lem_8310 (ha : AuxNs1162 h (2 ^ (y + c)) c' a) : AuxNs1162 (h + 1) y (c + c') a := by
  rw [AuxNs1162, aux_eq_lem_13682, ← add_assoc]
  exact ha.trans (aux_lem_28060 (h + 2) (aux_le_lem_8774 1 (y + c) c'))

theorem finset_lem_49 {f : ℕ → ℕ} (hf : ∀ i ≤ n, AuxNs1162 h y c (f i)) : AuxNs1162 h y c ((Finset.range (n + 1)).sup f) :=
  Finset.sup_le fun i hi => hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem aux_lem_18704 (ha : AuxNs1162 h y c a) : AuxNs1162 (h + 1) y (c + 2) a.factorial :=
  ((ha.up.aux_lem_612 ha).aux_sym_224 (Nat.factorial_le_pow a)).mono (by omega)

variable (hy : 20 ≤ y)
include hy

theorem aux_lem_24516 (hd : d + 1 ≤ y) : AuxNs1162 0 y 2 (auxDef_661 d) := by
  rw [auxDef_661, mul_pow]
  exact ((aux_lem_12288 (by omega) (by omega) hd : AuxNs1162 0 y 0 (2 ^ (d + 1))).mul
    (aux_lem_12288 (by omega) (by omega) hd : AuxNs1162 0 y 0 (d ^ (d + 1)))).mono (by decide)

theorem aux_lem_18689 (hk : k ≤ y) (hH : H ≤ y) (hd : d + 1 ≤ y) : AuxNs1162 0 y 20 (auxDef_9933 k H d) := by
  have c := @aux_lem_2205 0 y hy
  have aux_sym_5270 : AuxNs1162 0 y 0 k := aux_lem_24409 hk
  have H0 : AuxNs1162 0 y 0 H := aux_lem_24409 hH
  exact (aux_sym_5270.mul (((((c 8).mul (aux_sym_5270.pow 3)).mul (H0.add (c 1))).add ((aux_lem_24516 hy hd).mul H0)).add (c 1))).mono
    (by decide)

theorem aux_lem_3912 {m : ℕ} (hd : AuxNs1162 0 y 0 d) (hn : AuxNs1162 0 y 0 n) (hm : AuxNs1162 0 y 2 m) (hD : AuxNs1162 1 y 50 D)
    (ha : AuxNs1162 0 y 30 a) : AuxNs1162 3 y 100 (auxDef_1116 d n m D a) := by
  have c1 := @aux_lem_2205 1 y hy
  have c2 := @aux_lem_2205 2 y hy
  have aux_sym_10146 := @aux_lem_2205 3 y hy
  have side := ((c1 2).mul hn.up).mul hD
  have N : AuxNs1162 1 y 60 ((2 * auxDef_7611 n D) ^ n) := (((c1 2).mul (side.add (c1 1))).aux_lem_612 hn).mono (by decide)
  have T : AuxNs1162 1 y 65 (auxDef_13713 n D) :=
    (((hn.up.mul ((side.add ((c1 2).mul hD)).add (c1 1))).add (c1 1)).mul (hn.up.add (c1 1))).mono (by decide)
  have box : AuxNs1162 2 y 80 (auxDef_1522 n m D a) :=
    (hm.up.up.mul (((((hm.up.up.add (c2 1)).aux_lem_612 T).mul
      ((T.mul ((ha.up.add hD).add (c1 1))).add (c1 1)).up).add ha.up.up).add (c2 1))).mono (by decide)
  have det : AuxNs1162 2 y 90 (auxDef_6472 ((2 * auxDef_7611 n D) ^ n) (auxDef_13713 n D) (auxDef_1522 n m D a)) :=
    (((aux_lem_18704 N).mul ((T.add (c1 2)).up.aux_lem_612 N)).mul ((N.up.mul box).add (c2 1))).mono (by decide)
  exact ((N.add (c1 1)).up.up.mul ((aux_sym_10146 3).aux_lem_612 (((c2 2).mul hd.up.up).mul det))).mono (by decide)

theorem aux_lem_12894 (hn : n ≤ y) (hd : d + 1 ≤ y) (ha : AuxNs1162 0 y 20 a) : AuxNs1162 4 y 150 (auxDef_10772 n d a) := by
  have c := @aux_lem_2205 0 y hy
  have c1 := @aux_lem_2205 1 y hy
  have aux_sym_10146 := @aux_lem_2205 3 y hy
  have aux_sym_10046 := @aux_lem_2205 4 y hy
  have n0 : AuxNs1162 0 y 0 n := aux_lem_24409 hn
  have d0 : AuxNs1162 0 y 0 d := aux_lem_24409 (by omega)
  have L := aux_lem_24516 hy hd
  have ν : AuxNs1162 0 y 24 (2 * a * auxDef_661 d) := (((c 2).mul ha).mul L).mono (by decide)
  have e : AuxNs1162 0 y 30 (2 * a + 2 * a * auxDef_661 d + 2) := ((((c 2).mul ha).add ν).add (c 2)).mono (by decide)
  have h_step_8201 : AuxNs1162 1 y 12 (auxDef_8740 d) :=
    (((c1 4).mul (d0.up.pow 2)).mul (((d0.add (c 2)).exp.add (c1 1)).aux_lem_612 (d0.add (c 1)))).mono (by decide)
  have rel : AuxNs1162 1 y 40 (auxDef_11550 n d (2 * a * auxDef_661 d)) :=
    ((((((n0.mul ν).up.mul h_step_8201).add ((c 2).mul n0).up).add (c1 2)).aux_lem_612 n0).add (c1 1)).mono (by decide)
  have par : AuxNs1162 1 y 50 (auxDef_9929 n (auxDef_11550 n d (2 * a * auxDef_661 d))) :=
    ((aux_lem_18704 n0).mul ((rel.add (c1 1)).aux_lem_612 n0)).mono (by decide)
  have δ := aux_lem_3912 hy d0 n0 (((c 2).mul n0).mono (by decide)) par e
  have κ := (((((c 2).mul n0).up.mul ((c1 3).aux_lem_612 (d0.mul e))).up.up.mul δ).add (aux_sym_10146 1)).mono (show _ ≤ 110 by decide)
  have R := (((c 16).mul ((n0.add (c 1)).pow 2)).up.up.up.mul (κ.pow 4)).mono (show _ ≤ 120 by decide)
  have E := ((aux_sym_10046 3).aux_lem_612 (d0.up.up.up.mul (((n0.up.up.up.mul R).mul ν.up.up.up).add (aux_sym_10146 1)))).mono
    (show _ ≤ 135 by decide)
  exact (((c 2).mul L).up.up.up.up.mul (((((aux_sym_10046 4).mul E).mul
    ((((aux_sym_10146 2).mul R).add (aux_sym_10146 1)).aux_lem_612 n0.up.up).up).add (aux_sym_10046 1)).add (aux_sym_10046 2))).mono (by decide)

variable {S R : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
  (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → AuxNs1162 0 y 0 t → AuxNs1162 4 y 380 (S n d t))
  (hR : ∀ n d, n ≤ y → d ≤ y → AuxNs1162 4 y 420 (R n 0 d)) (hK : ∀ d, d ≤ y → AuxNs1162 1 y 20 (K d))
include hS hR hK

theorem aux_lem_23526 (hn : n ≤ y) (hd : d ≤ y) (ht : AuxNs1162 1 y 40 t) : AuxNs1162 5 y 450 (auxDef_11447 S R K n 0 d t) := by
  have c1 := @aux_lem_2205 1 y hy
  have aux_sym_4544 := @aux_lem_2205 5 y hy
  have n1 : AuxNs1162 1 y 0 n := aux_lem_24409 hn
  have d1 : AuxNs1162 1 y 0 d := aux_lem_24409 hd
  have K1 := hK d hd
  have q : AuxNs1162 1 y 50 (4 * d * (t + 1)) := (((c1 4).mul d1).mul (ht.add (c1 1))).mono (by decide)
  have le : y ≤ 2 ^ (y + 50) := (Nat.le_add_right y 50).trans Nat.lt_two_pow_self.le
  have s : AuxNs1162 5 y (50 + 380) (finsetDef_217 S n d t) := finset_lem_49 fun m hm =>
    aux_lem_8310 (hS _ m d _ (hy.trans le) ((hm.trans hn).trans le) (hd.trans le) (aux_lem_30414 q))
  have r : AuxNs1162 4 y 420 (aux_sym_8627 R n 0 d) := finset_lem_49 fun m hm => hR m d (hm.trans hn) hd
  have p := ((((c1 6).mul K1).mul (ht.add (c1 1))).mul d1).mul (n1.pow 3)
  have one := (c1 1).add (c1 0)
  have two := (c1 2).mul K1
  have first := (((c1 2).mul (p.mul one)).add ((p.mul (c1 0)).pow 2)).add (c1 1)
  have second := (((aux_sym_4544 2).mul ((K1.up.up.up.up.mul s).add (two.mul one).up.up.up.up)).add
    ((two.mul (c1 0)).pow 2).up.up.up.up).add (aux_sym_4544 1)
  exact (((first.up.up.up.up.add second).add r.up).add (aux_sym_4544 1)).mono (by decide)

theorem aux_lem_8339 (hn : n ≤ y) (hd : d ≤ y) (ha : AuxNs1162 0 y 20 a) (hD : AuxNs1162 0 y 20 D) :
    AuxNs1162 5 y 460 (finsetDef_235 (auxDef_11447 S R K) n d a D) := by
  have c := @aux_lem_2205 0 y hy
  have c1 := @aux_lem_2205 1 y hy
  have n0 : AuxNs1162 0 y 0 n := aux_lem_24409 hn
  have d0 : AuxNs1162 0 y 0 d := aux_lem_24409 hd
  have G : AuxNs1162 1 y 32 (2 * auxDef_3594 d a) :=
    ((c1 2).mul ((c1 2).mul ((c1 3).aux_lem_612 (d0.mul (((c 4).mul ha).add (c 1)))))).mono (by decide)
  have t : AuxNs1162 1 y 40 (2 * auxDef_3594 d a * n * a) := ((G.mul n0.up).mul ha.up).mono (by decide)
  have s := finset_lem_49 fun m (hm : m ≤ n) => aux_lem_23526 hy hS hR hK (hm.trans hn) hd t
  exact (((s.mul (((c 1).add (((c 2).mul n0).mul ha)).add hD).up.up.up.up.up).add
    (G.mul (n0.add (((c 2).mul d0).mul ha)).up).up.up.up.up).add (aux_lem_2205 hy 1)).mono (by decide)

theorem aux_lem_15870 (hk : k.factorial + 1 ≤ y) (hH : H ≤ y) :
    AuxNs1162 5 y 470 (finsetDef_59 (auxDef_11447 S R K) auxDef_9329 k H) := by
  have c := @aux_lem_2205 0 y hy
  have le : k ≤ y := (Nat.self_le_factorial k).trans (by omega)
  refine finset_lem_49 fun d hd => ?_
  have d0 : AuxNs1162 0 y 0 d := aux_lem_24409 (by omega)
  have a := aux_lem_18689 (d := d) hy le hH (by omega)
  have D : AuxNs1162 0 y 20 (auxDef_9329 k d * (1 + k * H)) :=
    (((c 2).mul (d0.pow 3)).mul ((c 1).add ((aux_lem_24409 le).mul (aux_lem_24409 hH)))).mono (by decide)
  have s := finset_lem_49 fun n (hn : n ≤ k) => (aux_lem_8339 (d := d) hy hS hR hK (hn.trans le) (by omega) a D).add
    (aux_lem_12894 (d := d) hy (hn.trans le) (by omega) a).up
  exact ((aux_lem_24516 (d := d) hy (by omega)).up.up.up.up.up.mul (s.add (aux_lem_2205 hy 1))).mono (by decide)

omit hy hS hR hK in
theorem aux_le_lem_6043 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) :
    finsetDef_329 A C k H ≤ finsetDef_59 A C k H :=
  Finset.sup_mono_fun fun _ _ => Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.sup_mono_fun fun _ _ => Nat.le_add_right _ _))

omit hS hR hK in
theorem aux_lem_33395 (hd : d ≤ y) : AuxNs1162 1 y 20 (auxDef_4992 d) := by
  have c := @aux_lem_2205 0 y hy
  have c1 := @aux_lem_2205 1 y hy
  have d0 : AuxNs1162 0 y 0 d := aux_lem_24409 hd
  exact (((c1 2).mul d0.up).mul ((d0.up.mul ((((c 2).mul (aux_lem_12288 (by omega) (by omega) hd :
    AuxNs1162 0 y 0 (6 ^ d))).add (c 1)).up.aux_lem_612 (d0.add (c 1)))).add (c1 1))).mono (by decide)

end

theorem aux_eq_lem_10337 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = aux_sym_8097 h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, aux_sym_8097]

theorem aux_le_lem_5059 {S R : ℕ → ℕ → ℕ → ℕ}
    (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → AuxNs1162 0 y 0 t → AuxNs1162 4 y 380 (S n d t))
    (hR : ∀ y n d, 20 ≤ y → n ≤ y → d ≤ y → AuxNs1162 4 y 420 (R n 0 d)) (k H : ℕ) :
    finsetDef_59 (auxDef_11447 S R auxDef_4992) auxDef_9329 k H ≤ signsExplicitInternal k H := by
  have hy : 20 ≤ k.factorial + H + 20 := by omega
  have key := aux_lem_15870 (k := k) (H := H) hy hS (fun n d => hR _ n d hy) (fun _ => aux_lem_33395 hy)
    (by omega) (by omega)
  rw [signsExplicitInternal, aux_eq_lem_10337, aux_sym_8097, aux_sym_8097, show k.factorial + H + 490 = k.factorial + H + 20 + 470 by omega]
  exact key

end AuxNs2861

theorem positivity_explicit_internal : PositivityThresholdWithInternal signsExplicitInternal ∧ PositivityFiniteWithInternal signsExplicitInternal := by
  obtain ⟨threshold, finite⟩ := aux_lem_28335 _ _ (aux_lem_1239 aux_lem_19873
    aux_lem_4456 aux_lem_966 aux_lem_13261 aux_lem_24104
    aux_lem_18562 aux_lem_11654) aux_lem_19024
  have le := AuxNs2861.aux_le_lem_5059
    (S := aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523)
    (R := auxDef_10265 (aux_decl_815 (aux_decl_823 auxDef_4095 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475)
      aux_decl_523)) auxDef_4992) (fun _ _ _ _ => AuxNs2861.aux_lem_14023)
    fun _ _ _ hy hn hd => AuxNs2861.aux_lem_26449 hy hn (Nat.zero_le _) hd
  exact ⟨fun k H a u simple eventually m hm => threshold k H a u simple eventually m
      (((AuxNs2861.aux_le_lem_6043 _ _ k H).trans (le k H)).trans hm),
    fun k H a u simple initial => finite k H a u simple fun m hm => initial m (hm.trans (le k H))⟩

end aux_sym_5167.AuxNs191.AuxNs380
