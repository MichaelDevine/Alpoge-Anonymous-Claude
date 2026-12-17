import Proofs.General.AuxDefs4
import Proofs.MvPolynomial.MvpolyIdealRingHom26

set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 Topology

namespace aux_sym_7646
namespace DerivationMvpolyNs38
variable {N : ℕ} {A B K J J' : Type} [CommRing A] [CommRing B] [Field K] (φ : A →+* B) (ψ : B →+* K)

theorem aux_eq_lem_14447 (G : J → aux_sym_123 N A) : gen (aux_sym_10091 φ G) = (gen G).map (map φ : aux_sym_123 N A →+* aux_sym_123 N B) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem aux_iff_lem_478 (G : J → aux_sym_123 N A) (x : Fin N → K) : aux_sym_7508 (gen (aux_sym_10091 φ G)) ψ x ↔ aux_sym_7508 (gen G) (ψ.comp φ) x := by
  rw [aux_eq_lem_14447]
  refine and_congr_right' ⟨fun h f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), fun h f m => ?_⟩
  have l : (gen G).map (map φ : aux_sym_123 N A →+* aux_sym_123 N B) ≤ RingHom.ker (eval₂Hom ψ x) :=
    Ideal.map_le_iff_le_comap.2 fun g q => (eval₂_map φ x ψ g).trans (h g q)
  exact l m

theorem aux_lem_22044 (G : J → aux_sym_123 N A) (x w : Fin N → K) (h : w ∈ aux_decl_207 (gen (aux_sym_10091 φ G)) ψ x) : w ∈ aux_decl_207 (gen G) (ψ.comp φ) x := fun f m => by
  have := h (map φ f) ((aux_eq_lem_14447 φ G).ge (Ideal.mem_map_of_mem _ m))
  simpa only [pderiv_map, eval₂_map] using this

variable {σ : AuxNs38} (P : AuxNs4935 σ A)

theorem aux_eq_lem_6248 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.aux_sym_10091 φ).aux_sym_283 ψ β x i = P.aux_sym_283 (ψ.comp φ) β x i :=
  funext fun j => by simp only [AuxNs4935.aux_sym_283, AuxNs4935.aux_sym_10091, eval₂_map]

theorem aux_eq_lem_436 (β : Fin σ.q) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    (P.aux_sym_10091 φ).aux_sym_198 ψ β x w = P.aux_sym_198 (ψ.comp φ) β x w := by
  simp only [AuxNs4935.aux_sym_198, AuxNs4935.aux_sym_10091, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map]

theorem aux_lem_15881 {G : J → aux_sym_123 σ.N A} {G' : J' → aux_sym_123 σ.N' A} (h : AuxStruct46 G G' P) : AuxStruct46 (aux_sym_10091 φ G) (aux_sym_10091 φ G') (P.aux_sym_10091 φ) := by
  refine ⟨fun β => ⟨(h.hom β).1.map φ, (h.hom β).2.1.map φ, fun i => ⟨congrArg (map φ) ((h.hom β).2.2 i).1, fun j => (((h.hom β).2.2 i).2 j).map φ⟩⟩,
    fun K _ ψ x o => ?_⟩
  have e : ∀ β, eval₂ ψ x ((P.aux_sym_10091 φ).h β) = eval₂ (ψ.comp φ) x (P.h β) := fun β => eval₂_map φ x ψ _
  obtain ⟨a, b⟩ := h.aux_sym_8060 K (ψ.comp φ) x ((aux_iff_lem_478 φ ψ G' x).1 o)
  simp only [e, aux_eq_lem_6248, aux_eq_lem_436, aux_iff_lem_478]
  exact ⟨a, fun β n => ⟨(b β n).1, fun β' n' => ⟨((b β n).2 β' n').1, fun w t => ((b β n).2 β' n').2 w fun c => aux_lem_22044 φ ψ G' x _ (t c)⟩⟩⟩

theorem aux_lem_7290 {n d a b : ℕ} {G : J → aux_sym_123 N A} (h : auxDef_2101 n d a b G) : auxDef_2101 n d 0 0 G := by
  obtain ⟨e, γ, -, c⟩ := h.2.2
  refine ⟨h.1, h.2.1, 0, fun _ _ => 1, fun _ _ => ?_, fun K _ ψ x n z => ?_⟩
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · obtain ⟨w, -, i, s, -⟩ := c K ψ x n z
    exact ⟨w, 1, i, s, one_ne_zero, fun l S => by simp⟩

theorem coeff_eq_of_derivation_lem_2 {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : aux_sym_123 N A) (α : Fin N →₀ ℕ) : (aux_decl_520 D F).coeff α = D (F.coeff α) := by
  simp only [aux_decl_520, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

end DerivationMvpolyNs38

theorem aux_lem_12492 : AuxStruct3 → auxDef_10510 := by
  intro o p k A J J' _ _ _ _ _ _ U Φ hU hΦ
  have holo : ∀ (N : ℕ) (f : aux_sym_123 N A), complexCoeffDef_6 U fun y => map (Φ y : A →+* ℂ) f := by
    intro N f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨fun N n d a b G hG => ⟨DerivationMvpolyNs38.aux_lem_7290 hG, AuxNs459.aux_sym_104 o.toAuxStruct206 G U (fun y => (Φ y : A →+* ℂ)) hG hU hΦ, fun q δ c y v aux_sym_6589 => ?_⟩,
    fun σ G G' P h h' hP => ⟨AuxNs459.aux_sym_104 o.toAuxStruct206 G U (fun y => (Φ y : A →+* ℂ)) h hU hΦ, AuxNs459.aux_sym_104 o.toAuxStruct206 G' U (fun y => (Φ y : A →+* ℂ)) h' hU hΦ,
      fun β => ⟨holo _ _, holo _ _, fun _ _ => holo _ _⟩, fun y _ => DerivationMvpolyNs38.aux_lem_15881 _ P hP⟩⟩
  funext j
  ext α
  simp only [aux_sym_2737, aux_decl_308, aux_sym_10091, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    DerivationMvpolyNs38.coeff_eq_of_derivation_lem_2, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact aux_sym_6589 _
  · have h0 : (G j).coeff α = 0 := by
      refine (hG.1 j).coeff_eq_zero fun aux_sym_8921 => hα ?_
      rw [finsetDef_141, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans aux_sym_8921, Finset.subset_univ _⟩
    simp [h0]

end aux_sym_7646
