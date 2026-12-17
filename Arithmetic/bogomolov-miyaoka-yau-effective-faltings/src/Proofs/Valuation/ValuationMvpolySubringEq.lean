module
public import Proofs.Valuation.ValuationMvpolyLocalRingLt
public import Proofs.Valuation.ValuationMvpolyAlgHomLe2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs5432
variable {S : AuxNs1802} {O : ValuationSubring S.E}

theorem aux_eq_lem_13837 {p : S.G.AuxStruct13 S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.AuxNs346 x)
    (hy : p.AuxNs346 y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.aux_lem_11091 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem aux_mem_lem_203 {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def aevalDef_21 (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem eq_of_aeval_lem_3 {p q : S.G.AuxStruct13 S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.AuxNs346 a) (hq : q.AuxNs346 w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).AuxNs346 (aevalDef_21 j o a w) ∧ aevalDef_21 j o a w o = 1 := by
  refine ⟨?_, by simp [aevalDef_21, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : aevalDef_21 j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [aevalDef_21, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem aeval_eq_lem_79 (hO : S.AuxNs6688 O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' : O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (h_step_17688 : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (aevalDef_21 j o x y l, aevalDef_21 j o x y₀ l, aevalDef_21 j o x₀ y l, aevalDef_21 j o x₀ y₀ l) ∈
      valuationSubringDef_3 O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := aeval_mem_of_mvpoly_alg_hom_lem_6 (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx h_step_17688
  refine ⟨fun l => ?_, aux_eq_lem_14337 hγ hγ' hB hc⟩
  have hA := aeval_mem_of_mvpoly_alg_hom_lem_6 (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx h_step_17688
  convert Subring.mul_mem _ hA (aux_mem_lem_1091 hγ hγ' hB hc) using 1
  simp [aevalDef_21, div_eq_mul_inv]

theorem aux_le_lem_1609 (hO : S.AuxNs6688 O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.auxDef_5983 o e)
    (h0 : (0 : S.G.AuxStruct13 S.E).AuxNs346 e) (h_step_32639 : ∀ l, e l ∈ O) {p q : S.G.AuxStruct13 S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.AuxNs346 x) (hq : q.AuxNs346 y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (h_step_25185 : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).AuxNs346 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.AuxNs294 O e := ⟨h_step_32639, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have h_step_44196 := AuxNs2802.aeval_lem_76 h0 h0 hj
    rw [sub_zero] at h_step_44196
    obtain ⟨u, -, h_step_12282⟩ := h0.aux_lem_11091 h_step_44196
    have aux_sym_8282 : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun h_step_12282 o
    obtain ⟨h_step_42856, o₁, -, ho₁⟩ := hj
    have h_step_32562 : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun h_step_12282 o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_step_42856 o)) ?_
    rw [aux_sym_8282]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, h_step_32562]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (h_step_32639 o₁))
  have h_step_30374 := aux_mem_lem_203 h_step_32639 hγ hxe
  have h_step_33697 := aux_mem_lem_203 h_step_32639 hγ' h_step_25185
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have h_step_45032 : aevalDef_21 j o e e = e := by
    obtain ⟨h, h1⟩ := eq_of_aeval_lem_3 h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact aux_eq_lem_13837 h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := aeval_eq_lem_79 hO hγ hγ' h_step_32639 h_step_32639 h_step_33697 h_step_32639 hee h_step_25185 hc
  obtain ⟨hn, hno⟩ := eq_of_aeval_lem_3 (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := aevalDef_21 j o e y
  have h_step_5777 : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [h_step_45032] at h
  have h_step_25538 := aux_mem_lem_203 h_step_32639 hγ' h_step_5777
  obtain ⟨hQ, hd, hd', h_step_47154⟩ := aeval_eq_lem_79 hO hγ hγ' h_step_30374 h_step_32639 h_step_25538 h_step_32639 hxe h_step_5777 hc
  obtain ⟨hz, h_step_49849⟩ := eq_of_aeval_lem_3 (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', h_step_44152⟩ := eq_of_aeval_lem_3 (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨h_step_23510, h_step_42944⟩ := eq_of_aeval_lem_3 (j := j) (o := o) h0 hn (fun h => by simp [h] at h_step_47154)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at h_step_23510
  have h_step_51485 : aevalDef_21 j o x e = x := aux_eq_lem_13837 hx' hp h_step_44152 hxo
  have h_step_46884 : aevalDef_21 j o e y' = y := aux_eq_lem_13837 h_step_23510 hq h_step_42944 hyo
  refine ⟨_, hz, h_step_49849, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [h_step_51485, h_step_46884, h_step_45032] at h

theorem aux_eq_zero_lem_1557 (hO : S.AuxNs6688 O) {u : S.G.AuxStruct13 S.E} {m : ℕ} (hu : S.AuxNs56 O u 0)
    (hm : O.valuation (m : S.E) = 1) (h_step_53620 : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨h_step_33697, o, ho, hyo⟩ := AuxNs2802.aux_lem_24991 hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have h_step_40763 : x o ≠ 0 := fun h => by simp [h] at hxo
  have h_step_7937 : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with h_step_49467
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with h_step_5548
  have h0 : (0 : S.G.AuxStruct13 S.E).AuxNs346 e := hy.smul (inv_ne_zero h_step_7937)
  have hu : u.AuxNs346 x' := hx.smul (inv_ne_zero h_step_40763)
  have h_step_34659 : e o = 1 := by simp [h_step_49467, h_step_7937]
  have h_step_44152 : x' o = 1 := by simp [h_step_5548, h_step_40763]
  have he : S.ω.auxDef_5983 o e := ⟨ho, h_step_34659, AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 S.homogeneous h0⟩
  have h_step_32639 : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [h_step_49467, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (h_step_33697 l)
  have h_step_18966 : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [h_step_5548, h_step_49467, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h_step_33697 l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with h_step_9741
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => h_step_18966 l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have h_step_4689 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).AuxNs346 z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, h_step_34659, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, h_step_49849, h_step_35465, aux_sym_6646⟩ := ih
      obtain ⟨z', hz', h_step_1544, h_step_53382⟩ := aux_le_lem_1609 hO he h0 h_step_32639 hz hu h_step_49849 h_step_44152 hγ hγ h_step_35465 hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (h_step_53382 l) (aux_sym_6646 l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', h_step_1544, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans h_step_4689) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, h_step_49849, -, h_step_9658⟩ := step m
  rw [h_step_53620] at hz
  have h_step_35465 : z = e := aux_eq_lem_13837 hz h0 h_step_49849 h_step_34659
  have h_step_41736 : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := h_step_9658 l
    rwa [h_step_35465, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have h_step_29846 : γ = 0 := by
    by_contra aux_sym_8036
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => h_step_41736 l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ aux_sym_8036, mul_assoc, mul_inv_cancel₀ aux_sym_8036, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have h_step_29514 : x' = e := funext fun l => by
    have h := hle l
    rw [h_step_29846] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [h_step_29514] at hu
  exact hu.ext h0

end AuxNs5432

open AuxNs5432 in
theorem aux_lem_32042 : AuxNs5432 := fun _ _ hO =>
  ⟨fun _ _ he h0 h_step_32639 _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe h_step_25185 => aux_le_lem_1609 hO he h0 h_step_32639 hp hq hxo hyo hγ hγ' hxe h_step_25185,
    fun _ _ hu hm h_step_53620 => aux_eq_zero_lem_1557 hO hu hm h_step_53620⟩

end AuxNs3019.AuxNs3294
