import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.MvPolynomial.MvpolyMatrixFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
variable {D : AuxStruct54} {C : D.AuxNs171} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : AuxStruct7 C m} {x : aux_sym_3583 D.n ℝ} {c₀ : Fin (C.r 3)} {g : AuxStruct92}
  {Λ : aux_sym_899 C ζ m₀ l Y'} {R : aux_sym_7730 D g}

theorem aux_sym_151 (C : D.AuxNs171) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem aux_mem_lem_833 (γ : D.aux_sym_5807 3) (h : x ∈ D.X) : aux_sym_47 γ.1 x ∈ D.X := aux_sym_122.aux_sym_7798 (((L.aux_lem_8125 D 3).1 _).1 γ.2).1 h
theorem aux_lem_27303 (γ : D.aux_sym_5807 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) :
    C.θ 3 (aux_sym_47 γ.1 x) c₀ ≠ 0 ∧ aux_sym_138 (C.θ 3) c₀ (aux_sym_47 γ.1 x) = aux_sym_138 (C.θ 3) c₀ x := by
  obtain ⟨s, s0, e⟩ := ((aux_sym_151 C).sep x h _ (aux_mem_lem_833 γ h)).2 ⟨γ, γ.2, rfl⟩
  exact ⟨e ▸ mul_ne_zero s0 h0, funext fun c => by rw [aux_sym_138, e]; exact mul_div_mul_left _ _ s0⟩
theorem aux_eq_lem_8349 {y : aux_sym_3583 D.n ℝ} (h : x ∈ D.X) (h' : y ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) (h1 : C.θ 3 y c₀ ≠ 0)
    (e : aux_sym_138 (C.θ 3) c₀ x = aux_sym_138 (C.θ 3) c₀ y) : ∃ γ : D.aux_sym_5807 3, y = aux_sym_47 γ.1 x :=
  let ⟨γ, a, b⟩ := ((aux_sym_151 C).sep x h y h').1 ⟨_, div_ne_zero h1 h0, funext fun c =>
    ((div_eq_iff h1).1 (congrFun e c).symm).trans (by rw [aux_sym_138, Pi.smul_apply, smul_eq_mul]; ring)⟩
  ⟨⟨γ, a⟩, b⟩
theorem aux_eq_lem_14590 (γ : D.aux_sym_5807 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) : Λ.U c₀ (aux_sym_47 γ.1 x) = Λ.aux_sym_8248 (Λ.ι γ)⁻¹ (Λ.U c₀ x) :=
  funext fun a => (div_eq_div_iff (pow_ne_zero _ (aux_lem_27303 γ h h0).1) (pow_ne_zero _ h0)).2 (by
    simpa using Λ.aux_sym_8472 γ x h a.1 ((Λ.ι γ)⁻¹.1 a.2) c₀)

theorem aux_sym_734 {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) :
    (∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧ ∀ U : Bool → Λ.A → E,
      (∀ g, AuxNs297 Λ U (O.comap ι) g ↔ AuxNs297 Λ (fun j => ι ∘ U j) O g) ∧
      ∀ v v' (ξ : Fin m → E) t, AuxStruct26 Λ v v' ξ U (O.comap ι) t ↔ AuxStruct26 Λ v v' (ι ∘ ξ) (fun j => ι ∘ U j) O t := by
  have aux_sym_5336 : ∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := fun z => (Valuation.isEquiv_of_val_le_one
    (v' := O.valuation.comap ι) fun x => ((O.comap ι).valuation_le_one_iff x).trans
      (O.valuation_le_one_iff (ι x)).symm).lt_one_iff_lt_one
  have aux_sym_5555 : ∀ (U : Bool → Λ.A → E) g, AuxNs297 Λ U (O.comap ι) g ↔ AuxNs297 Λ (fun j => ι ∘ U j) O g := fun U g =>
    forall_congr' fun a => (aux_sym_5336 _).trans (by rw [map_sub]; rfl)
  refine ⟨aux_sym_5336, fun U => ⟨aux_sym_5555 U, fun v v' ξ t => ?_⟩⟩
  have aux_sym_3657 : ∀ (W : Λ.A → E) (P : MvPolynomial _ ℤ), aeval (Sum.elim (ι ∘ ξ) (ι ∘ W)) P = ι (aeval (Sum.elim ξ W) P) :=
    fun W P => by rw [← Sum.comp_elim]; exact (comp_aeval_apply _ ι.toIntAlgHom P).symm
  cases t
  · refine forall_congr' fun g => imp_congr_left (forall₂_congr fun P Q => ?_)
    rw [show Λ.aux_sym_8248 g (ι ∘ U false) = ι ∘ Λ.aux_sym_8248 g (U false) from rfl]
    simp only [aux_sym_3657, aux_sym_5336, ← map_div₀, ← map_sub, map_eq_zero, ValuationSubring.mem_comap]
  exact exists_congr fun g => and_congr_left' (aux_sym_5555 U g)

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (aux_sym_4230 g n m)} {Γ : Subgroup (aux_sym_5458 g)} (h : AuxNs2555 I ζ T ξ Y J R S Γ) {p : aux_sym_4230 g n m}
include h
theorem aux_lem_2223 {Z : ℕ} (l : Y ≤ Z) : AuxNs2555 I ζ T ξ Z J R S Γ :=
  have e : (Y : ℝ) ≤ Z := Nat.cast_le.2 l
  { h with
    nd := ⟨h.nd.1, ⟨h.nd.2.1.1.trans e, h.nd.2.1.2.trans (Real.exp_le_exp.2 e)⟩, h.nd.2.2.trans l⟩
    aux_sym_5928 := ⟨h.aux_sym_5928.1, h.aux_sym_5928.2.1, fun w => (h.aux_sym_5928.2.2.1 w).imp fun _ => And.imp_left (·.trans e), h.aux_sym_5928.2.2.2⟩ }
theorem aux_mem_lem_406 (a : p ∈ S) : p.2.1 ∈ g.X := (h.aux_sym_5928.1.mem p a).2 1 Γ.one_mem
theorem aux_eq_lem_15893 (a : p ∈ S) (γ : aux_sym_5458 g) (j : Bool) :
    Λ.U I.c₀ (R.pt j (auxDef_2809 γ p.2.1)) = Λ.aux_sym_8248 (Λ.ι (R.ρ j γ))⁻¹ (Λ.U I.c₀ (R.pt j p.2.1)) := by
  rw [(R.mem j _ (aux_mem_lem_406 h a)).2]
  exact aux_eq_lem_14590 _ ((h.aux_sym_8060 p a).1.2 j).1 ((h.aux_sym_8060 p a).1.2 j).2.1

end aux_sym_6671.H.E
