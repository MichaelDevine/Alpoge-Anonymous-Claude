import Proofs.General.AuxDefs10
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem3
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff12
set_option autoImplicit false

namespace aux_sym_7646.D
open MvPolynomial aux_sym_4033 aux_sym_7646.B Set
namespace aux_sym_2249
variable {N q D : ℕ} {K : Type} [Field K] {I : Ideal (aux_sym_123 N K)} {G : Fin q → aux_sym_123 N K}

theorem aux_lem_29614 (o : AuxStruct94) {g : GL (Fin N) K} (s : submoduleIdealDef_4 D (move g I) G) (h : GL (Fin N) K) :
    submoduleIdealDef_4 D (move (g * h) I) fun j => subst h.val (G j) := fun f => by
  have c : ∀ (a b : GL (Fin N) K) (f : aux_sym_123 N K), a * b = 1 → subst b.val (subst a.val f) = f := fun a b f e => by
    rw [(o.subst N K f).2.1, ← Units.val_mul, e, Units.val_one, (o.subst N K f).1]
  obtain ⟨f, rfl⟩ : ∃ f', subst h.val f' = f := ⟨_, c h⁻¹ h f (inv_mul_cancel h)⟩
  have l : Function.LeftInverse (subst (h⁻¹).val) (subst h.val) := fun f => c h h⁻¹ f (mul_inv_cancel h)
  have e := Submodule.apply_mem_span_image_iff_mem_span (s := range G) (x := f)
    (f := (aeval fun i => ∑ j, C (h.val i j) * X j : aux_sym_123 N K →ₐ[K] aux_sym_123 N K).toLinearMap) l.injective
  rw [← range_comp] at e
  rw [← (o.move N K I g).2.2.1 h, (o.move N K (move g I) h).2.1 f]
  exact (e.trans (s f)).trans (and_congr_right fun _ => ⟨(o.subst N K f).2.2.1 _ D, fun u =>
    (congrArg (·.IsHomogeneous D) (l f)).mp ((o.subst N K _).2.2.1 _ D u)⟩)

theorem aux_sym_8365 (s : submoduleIdealDef_4 D I G) (m : GL (Fin q) K) : submoduleIdealDef_4 D I fun j => ∑ i, C (m.val j i) * G i := fun f => by
  refine Iff.trans (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) f) (s f)
  · exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨m.val j, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨(m⁻¹).val j, ?_⟩
    simp only [← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

variable [CharZero K]
theorem aux_sym_8265 {g : Matrix (Fin N) (Fin N) ℚ} (h : auxDef_237 g) : ∃ u : GL (Fin N) K, u.val = Matrix.of fun i j => (g i j : K) := by
  obtain ⟨g', e, -⟩ := h
  exact ⟨⟨(Rat.castHom K).mapMatrix g, (Rat.castHom K).mapMatrix g', by rw [← map_mul, e, map_one],
    by rw [← map_mul, mul_eq_one_comm.1 e, map_one]⟩, rfl⟩

theorem inj {y y' : Fin q × finsetDef_141 N D → K} (h : aux_sym_347 (mvpolyDef_64 N D q) y = aux_sym_347 (mvpolyDef_64 N D q) y') : y = y' := by
  have e : ∀ (y : Fin q × finsetDef_141 N D → K) i, (aux_sym_347 (mvpolyDef_64 N D q) y i.1).coeff i.2.1 = y i := fun y i =>
    (congrArg (·.coeff i.2.1) (AuxNs5525.eq_of_ring_hom_lem_44 (aeval y : _ →ₐ[ℚ] K).toRingHom fun α => X (i.1, α))).trans ((aux_sym_5752.aux_decl_138 _ i.2).trans (aeval_X y i))
  funext i
  rw [← e y i, h, e]

variable {ι : Type} {n s : ℕ} {U : Fin q → aux_sym_123 N (MvPolynomial ι ℚ)} {ψ : Fin s → MvPolynomial ι ℚ} (o : AuxStruct94)
include o
theorem aux_sym_302 [Fintype ι] (fb : ringHomAlgHomDef_46) (aux_sym_5862 : auxDef_7014) (lo : mvpolyDef_130) (aux_sym_4494 : mvpolyAlgHomAevalDef_24) (hom : ∀ j, (U j).IsHomogeneous D) {E : Type} [Field E]
    [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (range y) = ⊤) (ha : ∀ O, aux_sym_8606 ψ O y ↔ auxDef_3249 (N - (n + 1)) O (aux_sym_347 U y)) :
    (∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ y' : ι → K, AuxNs4126 y y' → aeval y' u ≠ 0 → ¬ auxDef_5538 n D (aux_sym_347 U y')) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      intermediateFieldMvpolyFinsetDef_4 y ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval y (w i) = aeval y u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset (aux_sym_123 (n + 1) K), ∀ y' : ι → K, AuxNs4126 y y' →
          aeval y' (u * u₀) ≠ 0 → auxDef_5538 n D (aux_sym_347 U y') → (∀ i, v i = aeval y' (w i) / aeval y' u₀) →
            ∃ z ∈ c, idealAlgHomAevalDef (aux_decl_279 (gen (aux_sym_347 U y'))) z := by
  by_cases aux_sym_3843 : auxDef_5538 n D (aux_sym_347 U y)
  swap
  · obtain ⟨u, u0, h⟩ := o.fld_1765 N n D E (Fin q) _ y _ top hom
    exact .inl ⟨u, u0, fun y' k ne p => aux_sym_3843 (h K y' k ne p)⟩
  obtain ⟨fa, R, _, _, x, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_3843
  obtain ⟨pt, -, -, up⟩ := o.fld_2073 N D E R (Fin q) _ x fa.1 g1
  obtain ⟨⟨R', _, _, j, aux_sym_6083⟩, up⟩ := up (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨p, m, τ, π, ind, h_step_47251, aux_sym_3724, fr⟩ := fb N n D E R R' (Fin q) _ y _ x j top fa pt g2 aux_sym_8244 aux_sym_10718 aux_sym_6083
  refine .inr ⟨p, τ, lo E _ s p y ψ τ top (aux_sym_5862 E _ s p m y ψ τ π top ind h_step_47251 fun O v => ?_), fun u₀ w hw => ?_⟩
  · have t : ((∀ i, y i ∈ O) ∧ auxDef_3249 (N - (n + 1)) O (aux_sym_347 U y)) ↔
        (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1 :=
      ⟨fun h => (ha O).2 h.2, fun h => ⟨h.1, (ha O).1 h⟩⟩
    have := fr O v
    rwa [t] at this
  · obtain ⟨u, χ, u0, h⟩ := aux_sym_4494 N n D E (Fin q) _ y _ top hom p τ u₀ w R' _ hw (up R' j aux_sym_8244 aux_sym_6083).1 (aux_sym_6083.2.2.trans g2) aux_sym_3724
    refine ⟨u, u0, fun v => ⟨{map (aeval v : _ →ₐ[ℚ] K).toRingHom χ}, fun y' k ne p' e => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩⟩
    rw [_root_.funext e]
    exact h K y' k ne p'

theorem aux_sym_1032 {a : ι → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ ι) ℚ} (aux_sym_9412 : ∀ y y' : ι → K, aux_sym_347 U y = aux_sym_347 U y' → y = y')
    (h2 : ∀ (y : ι → K) γ j, aux_sym_347 U (aux_sym_8472 a γ y) j = ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (aux_sym_347 U y j'))
    {y : ι → K} {g : GL (Fin N) K} (sd : submoduleIdealDef_4 D (move g I) (aux_sym_347 U y)) :
    (∀ γ ∈ aux_sym_10739 N q, ∃ g, submoduleIdealDef_4 D (move g I) (aux_sym_347 U (aux_sym_8472 a (Rat.cast ∘ γ) y))) ∧
      ∀ y', (∃ g, submoduleIdealDef_4 D (move g I) (aux_sym_347 U y')) → ∃ γ, y' = aux_sym_8472 a γ y := by
  refine ⟨fun γ hγ => ?_, fun y' ⟨g', h_step_1143⟩ => ?_⟩
  · obtain ⟨h, e⟩ := aux_sym_8265 (K := K) hγ.1
    obtain ⟨m, e'⟩ := aux_sym_8265 (K := K) hγ.2
    have := aux_sym_8365 (aux_lem_29614 o sd h) m
    rw [e, e'] at this
    rw [_root_.funext (h2 y (Rat.cast ∘ γ))]
    exact ⟨g * h, this⟩
  · have := aux_lem_29614 o sd (g⁻¹ * g')
    rw [mul_inv_cancel_left] at this
    generalize g⁻¹ * g' = h at this
    choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
      ((this (aux_sym_347 U y' j)).2 ((h_step_1143 _).1 (Submodule.subset_span ⟨j, rfl⟩)))
    refine ⟨Sum.elim (fun u => h.val u.1 u.2) fun u => m u.1 u.2, aux_sym_9412 _ _ (_root_.funext fun j => ?_)⟩
    rw [h2, ← hm]
    exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ (m j i)
end aux_sym_2249

attribute [local irreducible] mvpolyDef_64 finsetDef_141 in
theorem aux_lem_29424 : AuxStruct94 → ringHomAlgHomDef_46 → auxDef_7014 → mvpolyDef_130 → auxDef_6096 → mvpolyMatrixSumDef_16 → idealFinsetDef_4 → mvpolyAlgHomAevalDef_24 → intermediateFieldIdealFinsetDef := by
  intro o fb aux_sym_5862 lo of aux_sym_2072 lb aux_sym_4494 N n d K _ _ T fg
  obtain ⟨D, q, lb⟩ := lb N n d
  obtain ⟨s, ψ, a, ac, hom, ha⟩ := aux_sym_2072 N (N - (n + 1)) D q
  obtain ⟨c, hc⟩ := of _ _ K s a ψ _ T ac fg (aux_sym_123 (n + 1) K) (fun y => auxDef_5538 n D (aux_sym_347 (mvpolyDef_64 N D q) y))
    (fun y χ => idealAlgHomAevalDef (aux_decl_279 (gen (aux_sym_347 (mvpolyDef_64 N D q) y))) χ) fun E _ _ y top => aux_sym_2249.aux_sym_302 o fb aux_sym_5862 lo aux_sym_4494 hom top ((ha E).2 y).1
  refine ⟨c, fun I aux_sym_1573 => ?_⟩
  obtain ⟨l1, aux_sym_1247⟩ := lb K T I aux_sym_1573
  obtain ⟨h1, h2⟩ := ha K
  obtain ⟨y, ⟨g, sd⟩, χ, m, n0, R, _, _, x, t, aux_sym_5926, r⟩ := hc {y | ∃ g, submoduleIdealDef_4 D (move g I) (aux_sym_347 (mvpolyDef_64 N D q) y)}
    ⟨fun y h => h.elim fun g sd => aux_sym_2249.aux_sym_1032 o (fun _ _ => aux_sym_2249.inj) (fun y => (h2 y).2) sd, fun O hO => by
      obtain ⟨g, G, sd, go⟩ := aux_sym_1247 O hO
      obtain ⟨y, rfl⟩ := h1 G (l1 g G sd).2.1.1
      exact ⟨y, ⟨g, sd⟩, ((h2 y).1 O).2 go⟩⟩ fun y h => h.elim fun g sd => (l1 g _ sd).2
  rw [(l1 g _ sd).1, (o.move N K I g).2.2.2.2.2.1] at aux_sym_5926
  exact ⟨χ, m, n0, R, inferInstance, inferInstance, _, t, aux_sym_9099.aux_sym_192 o.move aux_sym_5926, r⟩

end aux_sym_7646.D
