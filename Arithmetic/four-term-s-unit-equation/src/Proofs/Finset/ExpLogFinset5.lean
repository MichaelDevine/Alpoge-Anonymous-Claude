module

public import Proofs.Matrix.MatrixTendstoEventually6
public import Proofs.Matrix.MatrixTendstoNhds3
import Proofs.Matrix.MatrixEq
import Proofs.Measure.MeasureEuclideanTendsto
import Proofs.Matrix.MatrixFinsetSum5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1314

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) (L : ℝ)

def auxDef_635 : aux_sym_10314 where
  V := finsetDef_450 E
  X _ := finsetDef_84 ρ κ I j
  T := aux_sym_2084 s I E j
  y := finsetDef_206 E j L
  wt := aux_sym_2735 s I E j
  aux_sym_6643 := -(L * aux_sym_2064 I j)

def finsetDef_322 (E : κ → Finset ℝ) : aux_sym_10314 :=
  aux_sym_5631 L (fun _ : ρ => aux_sym_340.aux_decl_189 (aux_sym_8238 I j)) (fun i => (aux_sym_10393 I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))

private theorem aux_lem_18698 : AuxNs74 (auxDef_635 s I E j L) (fun p : ρ × κ × aux_sym_8238 I j =>
    aux_sym_3773 s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := fun z => by
  simp only [auxDef_635, aux_sym_2084, Fintype.sum_prod_type, aux_eq_lem_3408]

private theorem aux_lem_17109 (r i ω) :
    (auxDef_635 s I E j L).aux_decl_350 (aux_sym_3773 s I E j r i ω) = s.β i - integralFinsetDef_2 (s.x i) I j - L * aux_sym_2064 I j := by
  refine congrArg (· + -(L * aux_sym_2064 I j)) (Fintype.sum_eq_single (α := finsetDef_450 E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]

private def optionDef_65 (p : ρ × κ × aux_sym_8238 I j) : ∀ v, (finsetDef_322 s I j L fun _ => E).X v :=
  Sum.rec (aux_sym_340.aux_sym_240 (fun _ : ρ => aux_sym_340.aux_decl_189 (aux_sym_8238 I j)) p.1 fun _ => p.2.2)
    (aux_sym_340.aux_sym_240 (fun i => (aux_sym_10393 I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.aux_sym_5829 (s.x p.2.1 e)))

variable {s I E j L} in
private theorem aux_eq_lem_12307 (r i ω) : optionDef_65 s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  aux_sym_340.aux_sym_8029 (a := fun _ : ρ => aux_sym_340.aux_decl_189 (aux_sym_8238 I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem aux_eq_lem_2816 (r i ω) : optionDef_65 s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  aux_sym_340.aux_sym_8029 (a := fun i => (aux_sym_10393 I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem aux_eq_lem_1499 (r i ω) (e : E) :
    optionDef_65 s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.aux_sym_5829 (s.x i e)) :=
  aux_sym_340.aux_sym_8029 (a := fun i => (aux_sym_10393 I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem aux_eq_lem_2211 (r ω) {i c} (h : c ≠ i) (l) :
    optionDef_65 s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  aux_sym_340.aux_lem_28492 (a := fun i => (aux_sym_10393 I j (s.x i) E).up (s.β i)) _ h l

private theorem aux_eq_lem_12144 {A : Type} {e : aux_sym_340 A} {ψ} (h : AuxNs5422.AuxNs5165 e ψ) (ω x) : e.T ω x = aux_sym_4076 (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · rw [aux_eq_lem_13159 hx, hx, h.one]
  · rw [aux_eq_zero_lem_1474 hx, h.zero ω x hx]

private theorem aux_lem_8395 :
    AuxNs74 (finsetDef_322 s I j L fun _ => E) (optionDef_65 s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) :=
  of_matrix_lem_268 L (fun _ => aux_eq_lem_12144 (AuxNs5422.AuxNs5165.aux_decl_189 _))
    (fun i => aux_eq_lem_12144 ((AuxNs5422.option_of_finset_lem I j (s.x i) E).up (s.β i))) _

private theorem aux_lem_21621 (p) : (finsetDef_322 s I j L fun _ => E).aux_decl_350 (optionDef_65 s I E j L p) =
    s.β p.2.1 - integralFinsetDef_2 (s.x p.2.1) I j - L * aux_sym_2064 I j := by
  refine (log_card_lem_17 ..).trans (congrArg (· - L * aux_sym_2064 I j) ?_)
  refine (congrArg₂ (· + ·) (aux_sym_340.aux_eq_lem_4136 _) (aux_sym_340.aux_eq_lem_4136 _)).trans ?_
  simp [aux_sym_340.aux_decl_350, aux_sym_340.aux_decl_189, aux_sym_340.up, aux_sym_10393, sub_eq_neg_add]

private theorem aux_lem_12672 : (finsetDef_322 s I j L fun _ => E).aux_sym_7606 (auxDef_635 s I E j L) := by
  refine (aux_lem_8395 s I E j L).aux_sym_4418 (aux_lem_18698 s I E j L) ?_ fun p =>
    ((aux_lem_21621 ..).trans (aux_lem_17109 ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := aux_sym_8238.aux_injective_lem_363 ht.2
    rfl
  have source (hl : (finsetDef_322 s I j L fun _ => E).y (.inr l) = 0) :
      optionDef_65 s I E j L (r, i, ω) (.inr l) = optionDef_65 s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := aux_sym_8238.aux_injective_lem_363 ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl : i = i' := Sum.inl.inj he.1
    by_cases hc : c = i
    · subst hc
      exact (aux_eq_lem_1499 ..).trans ((congrArg some he.2).trans (aux_eq_lem_1499 ..).symm)
    · exact (aux_eq_lem_2211 _ _ hc _).trans (aux_eq_lem_2211 _ _ hc _).symm

private theorem aux_lem_14845 : (auxDef_635 s I E j L).aux_sym_7606 ((finsetDef_322 s I j L fun _ => E).aux_sym_5038 (M := κ) (.inr none) id
    fun e : E => !₂[e * aux_sym_197 j, 0]) := by
  refine (aux_lem_18698 s I E j L).aux_sym_4418 ((aux_lem_8395 s I E j L).aux_sym_5038 _ _ _) ?_ fun p =>
    ((aux_lem_17109 ..).trans ((aux_sym_10314.aux_eq_lem_10015 ..).trans (aux_lem_21621 ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl : i = i' := h (.inl (.inr none)) rfl
    obtain rfl : ω = ω' := Option.some.inj
      ((aux_eq_lem_2816 ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (aux_eq_lem_2816 ..)))
    rfl
  · obtain rfl : r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl : ω = ω' := Option.some.inj
      ((aux_eq_lem_12307 ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (aux_eq_lem_12307 ..)))
    rfl
  · obtain rfl : i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((aux_eq_lem_1499 ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (aux_eq_lem_1499 ..))))

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem aux_le_lem_6774 (hE : ∀ i, AuxNs6574 (s.x i) E) :
    (finsetDef_322 s I j L fun i => aux_sym_2134 (s.x i)).ex F L ≤ (auxDef_635 s I E j L).ex F L :=
  ((of_matrix_lem_235 (fun _ => aux_sym_340.aux_sym_7606.aux_sym_169 _) (fun i => (aux_lem_21051 (aux_subset_lem_89 (hE i))).up le_rfl) _).trans
    (aux_lem_12672 s I E j L)).aux_lem_7908 F hL

theorem exp_log_le_lem_75 (hx : ∀ i, (s.x i).AuxNs392) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R) (hR : ∀ e ∈ E, e * aux_sym_197 j ≤ R) :
    (auxDef_635 s I E j L).ex F L ≤ (finsetDef_322 s I j L fun i => aux_sym_2134 (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e h_step_47806 h_step_32561 using fun i => aux_exists_lem_275 (I := I) (hx i) (aux_lem_1691 (hx i)) hE hR
  have h₁ := aux_sym_10314.exp_log_le_of_dist_lem F (M := κ) (finsetDef_322 s I j L fun _ => E) (.inr none) id (fun e : E => !₂[e * aux_sym_197 j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((AuxNs5422.norm_eq_lem_68 _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (AuxNs5422.aux_sym_6118 j))).trans_le (hR e e.2)))) hL
  have h₂ := exp_log_le_of_matrix_lem_7 F (s := L) hL h0 (fun _ : ρ => (aux_sym_340.aux_sym_7606.aux_sym_169 (aux_sym_340.aux_decl_189 (aux_sym_8238 I j))).aux_lem_23506 R)
    (fun i => (h_step_47806 i).up (s.β i)) (s.v.map (↑))
  have h₃ := le_of_matrix_lem_90 F (s := L) hL (fun _ : ρ => (aux_sym_340.aux_sym_7606.aux_sym_169 (aux_sym_340.aux_decl_189 (aux_sym_8238 I j))).aux_lem_13947)
    (fun i => (h_step_32561 i).up (s.β i)) (s.v.map (↑))
  refine ((aux_lem_14845 s I E j L).aux_lem_7908 F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem aux_lem_8296 (hF : F.AuxNs5223) (hx : ∀ i, (s.x i).AuxNs392) :
    (finsetDef_322 s I j L fun i => aux_sym_2134 (s.x i)).ex F L =
      (aux_sym_5631 1 (fun _ : ρ => (aux_sym_10296 I j aux_sym_1917.aux_sym_256).up (-0))
        (fun i => (aux_sym_10296 I j (aux_decl_870 (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  rw [finsetDef_322, ← of_matrix_lem_246 F hF ht, one_div_mul_cancel hL.ne']
  simp only [MatrixNs2.aux_eq_lem_8985]
  have aux_sym_8093 (e : aux_sym_340 (aux_sym_8238 I j)) : e.up (-0) = e := by simp [aux_sym_340.up]
  rw [aux_sym_8093]
  exact aux_sym_10314.aux_eq_lem_6537 F 1
    (of_matrix_lem_235 (fun _ => (aux_sym_340.aux_lem_32437 _).1.trans aux_lem_11482.2) (fun i => (aux_lem_27322 (hx i) ht.le).2.up le_rfl) _)
    (of_matrix_lem_235 (fun _ => aux_lem_11482.1.trans (aux_sym_340.aux_lem_32437 _).2) (fun i => (aux_lem_27322 (hx i) ht.le).1.up le_rfl) _)

end aux_sym_4249.AuxNs65.AuxNs1314
