import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixFinrank40
import Proofs.MvPolynomial.MvpolyRingHomSubfield
import Proofs.Polynomial.PolyIdealLocalizationEq
import Proofs.MvPolynomial.MvpolyPolySubmoduleIff
import Proofs.MvPolynomial.MvpolyIdealComplexEq
import Proofs.MvPolynomial.MvpolyMatrixIdealIff2
import Proofs.Complex.ComplexFinsetIUnionSubset
import Proofs.MvPolynomial.MvpolySubmoduleIdeal16
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.MvPolynomial.MvpolyIdealRingHomExists
import Proofs.MvPolynomial.MvpolySubmoduleIdealEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U.AuxStruct4
open aux_sym_6671 MvPolynomial Function

section
variable {D E : aux_sym_6671.AuxStruct54} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def auxDef_10757 (i : Fin j) (z : aux_sym_3583 E.n ℝ) : aux_sym_3583 D.n ℝ := fun a => z (e (i, a))

theorem aux_eq_lem_692 (z : aux_sym_3583 E.n ℝ) : aux_sym_4729.U.aux_sym_3452 e (fun i => auxDef_10757 e i z) = z := by
  funext k
  simp [aux_sym_4729.U.aux_sym_3452, auxDef_10757]

theorem aux_eq_lem_344 (p : Fin j → aux_sym_3583 D.n ℝ) (i : Fin j) : auxDef_10757 e i (aux_sym_4729.U.aux_sym_3452 e p) = p i := by
  funext a
  simp [aux_sym_4729.U.aux_sym_3452, auxDef_10757]

theorem aux_lem_27281 (aux_sym_9569 : aux_sym_4729.U.aux_sym_4191 e) (z : aux_sym_3583 E.n ℝ) : z ∈ E.X ↔ ∀ i, auxDef_10757 e i z ∈ D.X := by
  conv_lhs => rw [← aux_eq_lem_692 e z]
  exact aux_sym_9569.2.1 _

theorem prod_eq_of_complex_lem_25 {κ : Type} (f : Fin j → κ → ℂ) (c d : Fin j → κ) (i : Fin j) :
    (∏ l, f l (c l)) * ∏ l, f l (d l) = (∏ l, f l (update c i (d i) l)) * ∏ l, f l (update d i (c i) l) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h
    simp [mul_comm]
  · simp [update_of_ne h]

theorem of_complex_finset_lem_10 (aux_sym_9569 : aux_sym_4729.U.aux_sym_4191 e) {κ : Type} [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (m : aux_sym_9078.F.AuxNs400 D.X θ 𝒯) : ∃ h_step_53088 : Finset (Finset (Fin j → κ)), aux_sym_9078.F.AuxNs400 E.X (aux_sym_4729.U.aux_sym_178 e θ) h_step_53088 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, ?_, ?_, ?_⟩
  · intro z hz h0
    have h := (aux_lem_27281 e aux_sym_9569 z).1 hz
    have hc : ∀ i, ∃ t, θ (auxDef_10757 e i z) t ≠ 0 := fun i => Function.ne_iff.1 (m.ne _ (h i))
    choose c hc using hc
    have h1 : (∏ i, θ (auxDef_10757 e i z) (c i)) = 0 := congrFun h0 c
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) h1
  · intro z hz
    have h := (aux_lem_27281 e aux_sym_9569 z).1 hz
    choose T hT hT' using fun i => m.aux_sym_4076 _ (h i)
    refine ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, ?_⟩
    refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
    show (∏ i, θ (auxDef_10757 e i z) (c i)) ≠ 0
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)
  · rintro x hx0 ⟨T', h_step_13203, h_step_51764⟩ hrel
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h_step_13203
    have hT := Fintype.mem_piFinset.1 hT
    obtain ⟨c0, hc0, h_step_34581⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧
        ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
      by_cases hE : ∃ l, T l = ∅
      · obtain ⟨l, hl⟩ := hE
        obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hx0
        have hemp : (∅ : Finset κ) ∈ 𝒯 := by
          rw [← hl]
          exact hT l
        exact ⟨c0, hc0, fun _ => ⟨∅, hemp, by simp⟩⟩
      · push_neg at hE
        have aux_sym_8036 : ∀ l, (T l).Nonempty := fun l => by simpa [Finset.nonempty_iff_ne_empty] using hE l
        have hmem : ∀ c ∈ Fintype.piFinset T, x c ≠ 0 := fun c hc => Finset.prod_ne_zero_iff.1 h_step_51764 c hc
        refine ⟨fun l => (aux_sym_8036 l).choose, hmem _ (Fintype.mem_piFinset.2 fun l => (aux_sym_8036 l).choose_spec),
          fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht => hmem _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
        by_cases h : l = i
        · subst h
          simpa using ht
        · rw [update_of_ne h]
          exact (aux_sym_8036 l).choose_spec
    have aux_sym_2838 : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := by
      intro c d i
      have h := hrel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
        (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub
          ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) (fun τ _ => by
          simp only [eval_sub, eval_mul, eval_X]
          exact sub_eq_zero.2 (prod_eq_of_complex_lem_25 (fun l => θ (auxDef_10757 e l τ)) c d i))
      simp only [eval_sub, eval_mul, eval_X] at h
      exact sub_eq_zero.1 h
    have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
        x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := by
      intro c s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
        have h := aux_sym_2838 (fun l => if l ∈ s then c0 l else c l) c0 i
        have h1 : update (fun l => if l ∈ s then c0 l else c l) i (c0 i) =
            fun l => if l ∈ insert i s then c0 l else c l := by
          funext l
          by_cases hl : l = i
          · subst hl
            simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]
        rw [h1] at h
        simp only [hi, ↓reduceIte] at h
        linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
    have h_step_8957 : ∀ i (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ D.X, eval (θ τ) P = 0) →
        eval (fun t => x (update c0 i t)) P = 0 := by
      intro i k P hP hV
      have h := hrel k (rename (fun t => update c0 i t) P) hP.rename_isHomogeneous (fun τ hτ => by
        have hs := (aux_lem_27281 e aux_sym_9569 τ).1 hτ
        rw [eval_rename]
        have h3 : (aux_sym_4729.U.aux_sym_178 e θ τ ∘ fun t => update c0 i t) =
            fun t => (∏ l ∈ Finset.univ.erase i, θ (auxDef_10757 e l τ) (c0 l)) * θ (auxDef_10757 e i τ) t := by
          funext t
          show (∏ l, θ (auxDef_10757 e l τ) (update c0 i t l)) = _
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self,
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
        rw [h3, aux_sym_3620.U.aux_sym_8992.aux_sym_226 hP, hV _ (hs i), mul_zero])
      rw [eval_rename] at h
      exact h
    have h_step_51576 : ∀ i, (fun t => x (update c0 i t)) ≠ 0 := fun i h => hc0 (by
      have := congrFun h (c0 i)
      simpa using this)
    choose τ hτ aux_sym_5649 using fun i => m.image _ (h_step_51576 i) (h_step_34581 i) (h_step_8957 i)
    choose s hs0 hs using fun i => show ∃ s : ℂ, s ≠ 0 ∧ (fun t => x (update c0 i t)) = s • θ (τ i) from aux_sym_5649 i
    refine ⟨aux_sym_4729.U.aux_sym_3452 e τ, (aux_sym_9569.2.1 τ).2 hτ, ?_⟩
    show ∃ s : ℂ, s ≠ 0 ∧ x = s • aux_sym_4729.U.aux_sym_178 e θ (aux_sym_4729.U.aux_sym_3452 e τ)
    refine ⟨x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0))) (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i), ?_⟩
    funext c
    have hd := dec c Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
    have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrFun (hs i) (c i)
      simpa using this
    rw [Pi.smul_apply, smul_eq_mul]
    show x c = _ * ∏ i, θ (auxDef_10757 e i (aux_sym_4729.U.aux_sym_3452 e τ)) (c i)
    simp only [aux_eq_lem_344]
    rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
    ring

end

theorem aux_lem_2892 : aux_sym_4729.U.aux_sym_8992 := by
  intro D E j e C aux_sym_9569 W K hK h_step_52409 hW
  have hM := (C.base 3 (by norm_num) (by norm_num)).1.model
  obtain ⟨h_step_53088, hM'⟩ := of_complex_finset_lem_10 e aux_sym_9569 (C.θ 3) (C.𝒯 3) hM
  have aux_sym_5336 := aux_sym_9078.F.aux_decl_687 aux_sym_9078.F.aux_lem_18131
  have aux_sym_6806 := aux_sym_9078.F.aux_lem_26517 aux_sym_5336 aux_sym_9078.F.aux_lem_9893
  have p2 := aux_sym_9078.F.aux_lem_28185 aux_sym_5336 aux_sym_9078.F.aux_lem_9893 aux_sym_6806 aux_sym_9078.F.aux_lem_13358 (aux_sym_9078.F.aux_lem_17911 aux_sym_9078.F.aux_lem_3728)
  have n1 := (aux_sym_9078.F.aux_lem_28231 _ _ _ (aux_sym_6806 _ _ _ _ _ hM).1).2.2.2.2
  have aux_sym_6544 := (aux_sym_9078.F.aux_lem_28231 _ _ _ (aux_sym_6806 _ _ _ _ _ hM').1).2.2.2
  have H : aux_sym_3620.U.aux_sym_8992.aux_sym_10496 D.X (C.θ 3) E.X (aux_sym_4729.U.aux_sym_178 e (C.θ 3)) (aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)))
      (aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3))) (aux_sym_9078.F.auxDef_14139 E.X (aux_sym_9078.F.aux_sym_4243 (aux_sym_4729.U.aux_sym_178 e (C.θ 3))))
      (aux_sym_9078.F.dim E.X (aux_sym_9078.F.aux_sym_4243 (aux_sym_4729.U.aux_sym_178 e (C.θ 3)))) (aux_sym_4729.U.aux_sym_3452 e) id := by
    refine ⟨fun W K a b => ((p2 _ _ _ _ _ hM).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, hM.ne, (aux_sym_9078.F.aux_lem_9893 _ _ _ _ _ hM').1,
      fun W W' a => (aux_sym_6544.2 W a).2 W', fun τ h => ⟨(aux_sym_9569.2.1 τ).2 h, fun c => ?_⟩, Function.surjective_id⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · show (∏ i, C.θ 3 (auxDef_10757 e i (aux_sym_4729.U.aux_sym_3452 e τ)) (c i)) = _
      simp only [aux_eq_lem_344, id]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.aux_decl_21 hW K
  exact ⟨p, h1, h2, h4.trans (aux_sym_6544.1 _ _ h3)⟩

end aux_sym_4729.U.AuxStruct4
