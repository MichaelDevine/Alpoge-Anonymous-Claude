module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace69
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero10
public import Proofs.Derivation.DerivationMvpolyRingHomLe2
public import Proofs.Derivation.DerivationMvpolyAlgHomLe
public import Proofs.Submodule.SubmoduleAlgHomFinsetMem
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4532
open MvPolynomial

theorem submodule_alg_hom_mem_of_sum_lem {E K : Type} [Field E] [Field K] [Algebra E K] {g m p : ℕ}
    (e : Fin m → Fin g → E) (lam : Fin p → Fin g → E)
    (h_step_35436 : ∀ t : Fin g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (t : Fin g → K) (ht : ∀ i, ∑ a, lam i a • t a = 0) :
    t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨p', h_step_53604, h_step_4369⟩ := AuxNs5074.aux_lem_5640 (K := K) e
  refine (h_step_4369 t).1 fun i' => ?_
  let aux_sym_10258 : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let aux_sym_9700 : (Fin g → E) →ₗ[E] E := ∑ a, h_step_53604 i' a • LinearMap.proj a
  have aux_sym_5181 : ⨅ i, LinearMap.ker (aux_sym_10258 i) ≤ LinearMap.ker aux_sym_9700 := by
    intro s hs
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hs ⊢
    have hs' : ∀ i, ∑ a, lam i a * s a = 0 := fun i => by simpa [aux_sym_10258] using hs i
    have hK := (h_step_4369 fun a => algebraMap E K (s a)).2 (AuxNs5074.aux_mem_lem_1580 (h_step_35436 s hs')) i'
    simp only [Algebra.smul_def, ← map_mul, ← map_sum] at hK
    simpa [aux_sym_9700] using (algebraMap E K).injective (hK.trans (map_zero _).symm)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker aux_sym_5181)
  have h_step_36023 : ∀ a, h_step_53604 i' a = ∑ i, μ i * lam i a := by
    intro a
    have := congrArg (fun F : (Fin g → E) →ₗ[E] E => F (Pi.single a 1)) hμ
    simpa [aux_sym_9700, aux_sym_10258, Pi.single_apply] using this.symm
  simp_rw [h_step_36023, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, ht]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}

theorem aeval_sum_eq_lem_8 {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (lam : Fin ω.g → E) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) :
    ∑ a, lam a • ω.aux_sym_42 a o x D = ∑ l, (∑ a, lam a • aeval x (ω.c a o l)) * D (x l) := by
  simp only [AuxNs3590.aux_sym_42, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem of_alg_hom_lem_196 {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.auxDef_5983 o x) : ω.auxDef_5983 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, h.2.2 i, map_zero]⟩

theorem aux_eq_lem_5541 {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) (D' : L' → L')
    (h : ∀ l, D' (f (x l)) = f (D (x l))) : ω.aux_sym_42 a o (fun l => f (x l)) D' = f (ω.aux_sym_42 a o x D) := by
  simp only [AuxNs3590.aux_sym_42, h, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, map_sum, map_mul]

def derivationLinearMapDef {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) : Derivation E L L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eq_of_derivation_lem_5 {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) (D : Derivation E L L) :
    derivationLinearMapDef x D = D x := rfl

theorem sum_eq_lem_245 {E L : Type} [Field E] [Field L] [Algebra E L] {m : ℕ} (c : Fin m → L)
    (D : Fin m → Derivation E L L) (x : L) : (∑ j, c j • D j) x = ∑ j, c j * D j x := by
  rw [← eq_of_derivation_lem_5, map_sum]
  rfl

theorem sum_eq_zero_of_derivation_alg_hom_lem {E K K₂ : Type} [Field E] [CharZero E] [Field K] [Field K₂] [Algebra k E]
    [Algebra E K] [Algebra k K] [IsScalarTower k E K] [Algebra E K₂] [Algebra k K₂] [IsScalarTower k E K₂]
    (i' : K →ₐ[E] K₂) (lam : Fin ω.g → E) {o : Fin (r + 1)} {β : Fin (r + 1) → K}
    (h1 : ∀ D : Derivation E K K, ∑ a, lam a • ω.aux_sym_42 a o β D = 0) (D : Derivation E K₂ K₂) :
    ∑ a, lam a • ω.aux_sym_42 a o (fun l => i' (β l)) D = 0 := by
  obtain ⟨h, -, h_step_27417⟩ := derivation_mvpoly_ne_zero_lem (E := E) β
  have aux_sym_5060 : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => i' (β l)) q = i' (aeval β q) := fun q =>
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (i'.restrictScalars k) β q
  let a : Fin (r + 1) → (⊤ : Subalgebra E K) := fun l => ⟨∑ a, lam a • aeval β (ω.c a o l), trivial⟩
  have ha : ∀ D₀ : Derivation E K K, ∑ l, (a l : K) * D₀ (β l) = 0 := fun D₀ =>
    (aeval_sum_eq_lem_8 lam o β D₀).symm.trans (h1 D₀)
  have := h_step_27417 ⊤ (fun _ => trivial) (fun _ => trivial) a ha K₂ (i'.comp Subalgebra.topEquiv.toAlgHom) D
  rw [aeval_sum_eq_lem_8]
  simpa [a, aux_sym_5060, map_sum] using this

theorem aux_lem_8368 {E K₂ : Type} [Field E] [Field K₂] [Algebra k E] [Algebra k K₂] [Algebra E K₂]
    [IsScalarTower k E K₂] {m p m' : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_step_35436 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (o' : Fin (r + 1)) (z' : Fin (r + 1) → K₂) (σ : Fin m' → Fin (r + 1)) (D' : Fin m → Derivation E K₂ K₂)
    (aux_sym_5181 : ∀ D : Derivation E K₂ K₂, (∀ a, ω.aux_sym_42 a o' z' D = 0) → ∀ l, D (z' l) = 0)
    (h_step_18795 : ∀ j a, ω.aux_sym_42 a o' z' (D' j) = -algebraMap E K₂ (e j a))
    (hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0)
    (l : Fin (r + 1)) :
    ∃ (A : Fin p → K₂) (B : Fin m' → K₂), ∀ D : Derivation E K₂ K₂,
      D (z' l) = ∑ j, A j * ∑ a, lam j a • ω.aux_sym_42 a o' z' D + ∑ s, B s * D (z' (σ s)) := by
  classical
  let aux_sym_2083 : Fin ω.g → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun a => ∑ l, aeval z' (ω.c a o' l) • derivationLinearMapDef (z' l)
  have h_step_48563 : ∀ a D, aux_sym_2083 a D = ω.aux_sym_42 a o' z' D := fun a D => by
    simp [aux_sym_2083, eq_of_derivation_lem_5, AuxNs3590.aux_sym_42, smul_eq_mul]
  let θ : Fin p → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun j => ∑ a, algebraMap E K₂ (lam j a) • aux_sym_2083 a
  have hθ : ∀ j D, θ j D = ∑ a, lam j a • ω.aux_sym_42 a o' z' D := fun j D => by
    simp [θ, h_step_48563, Algebra.smul_def]
  let aux_sym_10258 : Fin p ⊕ Fin m' → Derivation E K₂ K₂ →ₗ[K₂] K₂ := Sum.elim θ fun s => derivationLinearMapDef (z' (σ s))
  have key : derivationLinearMapDef (z' l) ∈ Submodule.span K₂ (Set.range aux_sym_10258) := by
    refine mem_span_of_iInf_ker_le_ker fun D hD => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hD
    have h_step_54098 : ∀ j, ∑ a, lam j a • ω.aux_sym_42 a o' z' D = 0 := fun j => (hθ j D).symm.trans (hD (Sum.inl j))
    obtain ⟨α', hα'⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1
      (submodule_alg_hom_mem_of_sum_lem e lam h_step_35436 (fun a => ω.aux_sym_42 a o' z' D) h_step_54098)
    have aux_sym_6647 : ∀ l, D (z' l) + ∑ j, α' j * D' j (z' l) = 0 := by
      have hk := aux_sym_5181 (D + ∑ j, α' j • D' j) fun a => by
        rw [← h_step_48563 a, map_add, map_sum]
        simp only [map_smul]
        simp only [h_step_48563, h_step_18795, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
        have h3 := congrFun hα' a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        rw [← h3, add_neg_cancel]
      intro l
      have h := hk l
      rwa [Derivation.add_apply, sum_eq_lem_245] at h
    have hs : ∀ s, ∑ j, α' j * D' j (z' (σ s)) = 0 := fun s => by
      have h := aux_sym_6647 (σ s)
      rwa [show D (z' (σ s)) = 0 from hD (Sum.inr s), zero_add] at h
    rw [LinearMap.mem_ker, eq_of_derivation_lem_5]
    have h := aux_sym_6647 l
    rwa [hσ α' hs l, add_zero] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1 key
  refine ⟨fun j => c (Sum.inl j), fun s => c (Sum.inr s), fun D => ?_⟩
  have aux_sym_10106 := congrArg (fun F : Derivation E K₂ K₂ →ₗ[K₂] K₂ => F D) hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, aux_sym_10258,
    Sum.elim_inl, Sum.elim_inr, hθ, eq_of_derivation_lem_5, smul_eq_mul] at aux_sym_10106
  exact aux_sym_10106.symm

theorem aux_lem_9777 (hρ : AuxNs70 ρ) (G : ω.AuxNs4382) (aux_sym_2720 : ω.aux_decl_392)
    {E K K₀ : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field K] [Field K₀] [Algebra k E] [Algebra E K]
    [Algebra k K] [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    {m p : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_step_35436 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    {o : Fin (r + 1)} {β : Fin (r + 1) → K} (hβ : ω.auxDef_5983 o β)
    (h1 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.aux_sym_42 a o β D = 0)
    (h2 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.aux_sym_42 a o β D = algebraMap E K (e j a))
    {h_step_41578 : Fin (r + 1)} {ζ : Fin (r + 1) → K₀} (hζ : ω.auxDef_5983 h_step_41578 ζ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (β₂ z' : Fin (r + 1) → K₂) (o' : Fin (r + 1)) (j₀ : Fin G.n) (m' : ℕ)
      (σ : Fin m' → Fin (r + 1)) (A : Fin (r + 1) → Fin p → K₂) (B : Fin (r + 1) → Fin m' → K₂),
      ω.auxDef_5983 o β₂ ∧ ω.auxDef_5983 o' z' ∧
      (∀ (D : Derivation E K₂ K₂) i, ∑ a, lam i a • ω.aux_sym_42 a o β₂ D = 0) ∧
      aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') ≠ 0 ∧
      (∀ l, z' l * aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') =
        aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ l)) ∧
      Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) ∧
      ∀ (D : Derivation E K₂ K₂) l, D (z' l) =
        ∑ i, A l i * ∑ a, lam i a • ω.aux_sym_42 a o' z' D + ∑ s, B l s * D (z' (σ s)) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', aux_sym_9549⟩ := derivation_alg_hom_eq_zero_lem k E K₀ K
  choose aux_sym_7535 h_step_17915 using h2
  choose D' h_step_485 h_step_22940 using fun j => aux_sym_9549 (aux_sym_7535 j)
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  set β₂ : Fin (r + 1) → K₂ := fun l => i' (β l)
  have hζ₂ : ω.auxDef_5983 h_step_41578 ζ₂ := of_alg_hom_lem_196 (i.restrictScalars k) hζ
  have h_step_44594 : ω.auxDef_5983 o β₂ := of_alg_hom_lem_196 (i'.restrictScalars k) hβ
  have hB : ∀ (D : Derivation E K₂ K₂) j, ∑ a, lam j a • ω.aux_sym_42 a o β₂ D = 0 := fun D j =>
    sum_eq_zero_of_derivation_alg_hom_lem i' (lam j) (h1 · j) D
  have hint : ∀ {o : Fin (r + 1)} {x : Fin (r + 1) → K₂}, ω.auxDef_5983 o x → InteriorInternal ω.Λ x :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨h_step_48591, h_step_8033⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hζ₂.2.2 (hint hζ₂)
  obtain ⟨PB, h_step_55255⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_44594.2.2 (hint h_step_44594)
  obtain ⟨j₀, l₀, aux_sym_8036⟩ := G.complete K₂ h_step_48591 PB ζ₂ β₂ h_step_8033 h_step_55255
  set lv : Fin (r + 1) → K₂ := fun l => aeval (Sum.elim ζ₂ β₂) (G.law j₀ l)
  have hsub : ((G.group K₂).sub h_step_48591 PB).AuxNs346 lv := G.sound K₂ h_step_48591 PB ζ₂ β₂ h_step_8033 h_step_55255 j₀ l₀ aux_sym_8036
  obtain ⟨o', h_step_26948, ho'⟩ := hsub.aux_lem_175
  set z' : Fin (r + 1) → K₂ := (lv o')⁻¹ • lv
  have h_step_9769 : ((G.group K₂).sub h_step_48591 PB).AuxNs346 z' := hsub.smul (inv_ne_zero ho')
  have h_step_19524 : ω.auxDef_5983 o' z' := ⟨h_step_26948, by simp [z', ho'], h_step_9769.aeval_lem_2 hρ⟩
  have hinv : ∀ (D : Derivation E K₂ K₂) a, ω.aux_sym_42 a o' z' D = ω.aux_sym_42 a h_step_41578 ζ₂ D - ω.aux_sym_42 a o β₂ D :=
    fun D a => G.invariant K₂ h_step_48591 PB ζ₂ β₂ z' h_step_41578 o o' h_step_8033 h_step_55255 h_step_9769 hζ₂ h_step_44594 h_step_19524 a (D.restrictScalars k)
  have h_step_18795 : ∀ j a, ω.aux_sym_42 a o' z' (D' j) = -algebraMap E K₂ (e j a) := by
    intro j a
    have aux_sym_6589 := aux_eq_lem_5541 (ω := ω) (i'.restrictScalars k) a o β (aux_sym_7535 j) (D' j) (fun l => h_step_22940 j (β l))
    rw [h_step_17915] at aux_sym_6589
    rw [hinv, show ω.aux_sym_42 a o β₂ (D' j) = _ from aux_sym_6589.trans (i'.commutes _)]
    simp [AuxNs3590.aux_sym_42, ζ₂, h_step_485]
  let aux_sym_9930 : Matrix (Fin m) (Fin (r + 1)) K₂ := fun j l => D' j (z' l)
  obtain ⟨m', ev, σ, h_step_22984, hδ, h_step_42323⟩ :=
    IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range (Matrix.vecMulLinear aux_sym_9930))
  choose α hα using fun s => LinearMap.mem_range.1 (h_step_22984 s)
  let D'' : Fin m' → Derivation E K₂ K₂ := fun s => ∑ j, α s j • D' j
  have h_step_32771 : ∀ s l, D'' s (z' l) = ev s l := by
    intro s l
    rw [← hα s, sum_eq_lem_245]
    rfl
  have h_step_10871 : ∀ s a, D'' s (i a) = 0 := by
    intro s a
    simp [D'', sum_eq_lem_245, h_step_485]
  have hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) :=
    ring_hom_eval_injective_of_derivation_lem i _ D'' h_step_10871 fun s s' => by rw [h_step_32771]; exact hδ s s'
  have hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0 := by
    intro α hs l
    have h5 := h_step_42323 (Matrix.vecMulLinear aux_sym_9930 α) ⟨α, rfl⟩
    have h0 : ∀ s, Matrix.vecMulLinear aux_sym_9930 α (σ s) = 0 := hs
    simp only [h0, zero_smul, Finset.sum_const_zero] at h5
    exact congrFun h5 l
  choose A B hAB using aux_lem_8368 e lam h_step_35436 o' z' σ D'
    (fun D h l => aux_sym_2720 K₂ o' z' h_step_19524 (D.restrictScalars k) h l) h_step_18795 hσ
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i, β₂, z', o', j₀, m', σ,
    A, B, h_step_44594, h_step_19524, hB, ho', fun l => ?_, hinj, fun D l => hAB l D⟩
  show (lv o')⁻¹ * lv l * lv o' = lv l
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ho', one_mul]

end AuxNs3019.AuxNs3294.AuxNs4532
