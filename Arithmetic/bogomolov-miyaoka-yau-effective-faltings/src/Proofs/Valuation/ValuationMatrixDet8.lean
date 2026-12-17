import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs5317

section Value

variable {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F)

def ringHomComapDef_5 (γ : (V.comap (σ : F →+* F)).ValueGroup) : V.ValueGroup :=
  V.valuation (σ (Function.surjInv (V.comap (σ : F →+* F)).valuation_surjective γ))

theorem ring_hom_comap_eq_lem_5 (f : F) : ringHomComapDef_5 σ V ((V.comap (σ : F →+* F)).valuation f) = V.valuation (σ f) :=
  (comap_iff_of_ring_hom_lem_31 V (σ : F →+* F) _ _).1 (Function.surjInv_eq _ _)

theorem iff_of_ring_hom_comap_lem_2 (a b : (V.comap (σ : F →+* F)).ValueGroup) : ringHomComapDef_5 σ V a ≤ ringHomComapDef_5 σ V b ↔ a ≤ b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [ring_hom_comap_eq_lem_5, ring_hom_comap_eq_lem_5]
  exact (comap_iff_of_ring_hom_lem_28 V (σ : F →+* F) f g).symm

theorem aux_mono_lem_48 : Monotone (ringHomComapDef_5 σ V) := fun _ _ h => (iff_of_ring_hom_comap_lem_2 σ V _ _).2 h

theorem iff_of_ring_hom_comap_lem {a b : (V.comap (σ : F →+* F)).ValueGroup} : ringHomComapDef_5 σ V a = ringHomComapDef_5 σ V b ↔ a = b := by
  simp only [le_antisymm_iff, iff_of_ring_hom_comap_lem_2]

theorem eq_of_ring_hom_comap_lem (a b : (V.comap (σ : F →+* F)).ValueGroup) : ringHomComapDef_5 σ V (a * b) = ringHomComapDef_5 σ V a * ringHomComapDef_5 σ V b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [← map_mul, ring_hom_comap_eq_lem_5, ring_hom_comap_eq_lem_5, ring_hom_comap_eq_lem_5, map_mul, map_mul]

theorem aux_eq_zero_lem_1221 : ringHomComapDef_5 σ V 0 = 0 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_zero, ring_hom_comap_eq_lem_5, map_zero, map_zero]

theorem aux_eq_lem_13376 : ringHomComapDef_5 σ V 1 = 1 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_one, ring_hom_comap_eq_lem_5, map_one, map_one]

theorem eq_of_ring_hom_comap_lem_2 (a : (V.comap (σ : F →+* F)).ValueGroup) (n : ℕ) : ringHomComapDef_5 σ V (a ^ n) = ringHomComapDef_5 σ V a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, aux_eq_lem_13376]
  | succ n ih => rw [pow_succ, eq_of_ring_hom_comap_lem, ih, pow_succ]

theorem eq_of_ring_hom_comap_lem_7 (a b : (V.comap (σ : F →+* F)).ValueGroup) :
    ringHomComapDef_5 σ V (max a b) = max (ringHomComapDef_5 σ V a) (ringHomComapDef_5 σ V b) :=
  (aux_mono_lem_48 σ V).map_max

theorem eq_of_ring_hom_finset_lem_5 {ι : Type} (s : Finset ι) (g : ι → (V.comap (σ : F →+* F)).ValueGroup) :
    ringHomComapDef_5 σ V (s.sup g) = s.sup fun i => ringHomComapDef_5 σ V (g i) :=
  Finset.apply_sup_eq_sup_comp _ (eq_of_ring_hom_comap_lem_7 σ V) (by simp only [bot_eq_zero, aux_eq_zero_lem_1221])

end Value

section Span

theorem submodule_subset_lem {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    (A : Set M) : T '' (Submodule.span R A : Set M) ⊆ Submodule.span R' (T '' A) := by
  rintro _ ⟨m, hm, rfl⟩
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hT]; exact Submodule.smul_mem _ _ hx

theorem submodule_eq_lem_13 {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span R' (T '' A) = Submodule.span R' (T '' B) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact submodule_subset_lem f T hT B ⟨a, h ▸ Submodule.subset_span ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact submodule_subset_lem f T hT A ⟨a, h.symm ▸ Submodule.subset_span ha, rfl⟩

end Span

section Maps

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : AuxNs1877 Ω F F)

def auxDef_889 (ρ : ℕ) : aux_sym_5458 F ρ →+ aux_sym_5458 F ρ where
  toFun g := (j.σ ∘ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def auxDef_4935 : F × F →+ F × F where
  toFun g := (j.σ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def ringHomDef_102 (τ : Ω ≃+* Ω) (ρ : ℕ) : (Fin ρ → Ω) →+ (Fin ρ → Ω) where
  toFun v := τ ∘ v
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

def ringHomComapDef (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) : V := ⟨j.σ c, ValuationSubring.mem_comap.1 c.2⟩

theorem eq_of_ring_hom_comap_lem_3 {ρ : ℕ} (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : aux_sym_5458 F ρ) :
    auxDef_889 j ρ (c • g) = ringHomComapDef j V c • auxDef_889 j ρ g := by
  ext i <;> simp [auxDef_889, ringHomComapDef, Algebra.smul_def]

theorem eq_of_ring_hom_comap_lem_4 (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : F × F) :
    auxDef_4935 j (c • g) = ringHomComapDef j V c • auxDef_4935 j g := by
  ext <;> simp [auxDef_4935, ringHomComapDef, Algebra.smul_def]

def valuationRingHomNnrealDef_3 (τ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer) : b.integer :=
  ⟨τ c, by rw [Valuation.mem_integer_iff, ← h]; exact c.2⟩

theorem eq_of_valuation_ring_hom_lem (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer)
    (v : Fin ρ → Ω) : ringHomDef_102 τ ρ (c • v) = valuationRingHomNnrealDef_3 τ h c • ringHomDef_102 τ ρ v := by
  ext i; simp [ringHomDef_102, valuationRingHomNnrealDef_3, Subring.smul_def]

theorem submodule_iff_of_valuation_ring_hom_lem (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a))
    (A : Set (Fin ρ → Ω)) (w : Fin ρ → Ω) :
    τ ∘ w ∈ Submodule.span b.integer ((τ ∘ ·) '' A) ↔ w ∈ Submodule.span b'.integer A := by
  constructor
  · intro hw
    have h' : ∀ a, b a = b' (τ.symm a) := fun a => by rw [h, τ.apply_symm_apply]
    have := submodule_subset_lem (valuationRingHomNnrealDef_3 τ.symm h') (ringHomDef_102 τ.symm ρ) (eq_of_valuation_ring_hom_lem τ.symm h') _ ⟨τ ∘ w, hw, rfl⟩
    have e : ∀ v : Fin ρ → Ω, τ.symm ∘ (τ ∘ v) = v := fun v => by ext; simp
    simpa [ringHomDef_102, Set.image_image, e] using this
  · intro hw
    exact submodule_subset_lem (valuationRingHomNnrealDef_3 τ h) (ringHomDef_102 τ ρ) (eq_of_valuation_ring_hom_lem τ h) A ⟨w, hw, rfl⟩

end Maps

section h_step_29958

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : AuxNs1877 Ω F F}

theorem eq_of_finset_lem_357 (d : Finset (AuxNs5020 Ω F ρ)) :
    (aux_sym_4847 (d.image (AuxNs5020.aux_sym_192 j)) : Set (Fin ρ → Ω)) = (j.τ ∘ ·) '' (aux_sym_4847 d : Set (Fin ρ → Ω)) := by
  simp only [aux_sym_4847, Finset.coe_image, Set.image_image]; rfl

theorem eq_of_finset_lem_385 (d : Finset (AuxNs5020 Ω F ρ)) :
    (aux_sym_7356 (d.image (AuxNs5020.aux_sym_192 j)) : Set (aux_sym_5458 F ρ)) = auxDef_889 j ρ '' (aux_sym_7356 d : Set (aux_sym_5458 F ρ)) := by
  simp only [aux_sym_7356, Finset.coe_image, Set.image_image]; rfl

theorem iff_of_valuation_nnreal_lem_4 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (AuxNs5020 Ω F ρ)) (v : Fin ρ → Ω) :
    j.τ ∘ v ∈ aux_decl_65 b (d.image (AuxNs5020.aux_sym_192 j)) ↔ v ∈ aux_decl_65 b' d := by
  have e : ∀ i : AuxNs5020 Ω F ρ, (AuxNs5020.aux_sym_192 j i).c • (j.τ ∘ v) = j.τ ∘ (i.c • v) := fun i => by
    ext; simp [AuxNs5020.aux_sym_192]
  simp only [aux_decl_65, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e, eq_of_finset_lem_357, submodule_iff_of_valuation_ring_hom_lem j.τ h]

theorem aux_eq_lem_76 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (AuxNs5020 Ω F ρ)) :
    aux_decl_65 b (d.image (AuxNs5020.aux_sym_192 j)) = (j.τ ∘ ·) '' aux_decl_65 b' d := by
  ext v
  constructor
  · intro aux_sym_6589
    have e : j.τ ∘ (j.τ.symm ∘ v) = v := by ext; simp
    refine ⟨j.τ.symm ∘ v, (iff_of_valuation_nnreal_lem_4 h d _).1 (by rw [e]; exact aux_sym_6589), e⟩
  · rintro ⟨v, aux_sym_6589, rfl⟩
    exact (iff_of_valuation_nnreal_lem_4 h d v).2 aux_sym_6589

theorem eq_of_ring_hom_lem_416 (τ : Ω ≃+* Ω) {ι : Type} [Fintype ι] (κ v : ι → Ω) (hκ : ∀ i, τ (κ i) = κ i) :
    κ ⬝ᵥ (τ ∘ v) = τ (κ ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul, hκ]

theorem eq_of_matrix_ring_hom_lem_9 (τ : Ω ≃+* Ω) (Ξ : Matrix (Fin r) (Fin ρ) Ω) (h_step_53136 : ∀ a i, τ (Ξ a i) = Ξ a i)
    (w : Fin ρ → Ω) (a : Fin r) : (Ξ *ᵥ (τ ∘ w)) a = τ ((Ξ *ᵥ w) a) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, h_step_53136]

variable (j) in
theorem ring_hom_comap_eq_of_finset_lem (V : ValuationSubring F) (d : Finset (AuxNs5020 Ω F ρ)) :
    aux_sym_6786 (d.image (AuxNs5020.aux_sym_192 j)) V = ringHomComapDef_5 j.σ V (aux_sym_6786 d (V.comap (j.σ : F →+* F))) := by
  rw [aux_sym_6786, aux_sym_6786, eq_of_ring_hom_finset_lem_5, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (ring_hom_comap_eq_lem_5 _ _ _).symm

variable (j) in
theorem aux_eq_lem_12904 (V : ValuationSubring F) (d : Finset (AuxNs5020 Ω F ρ)) :
    aux_sym_178 (d.image (AuxNs5020.aux_sym_192 j)) V = ringHomComapDef_5 j.σ V (aux_sym_178 d (V.comap (j.σ : F →+* F))) := by
  rw [aux_sym_178, aux_sym_178, eq_of_ring_hom_finset_lem_5, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (ring_hom_comap_eq_lem_5 _ _ _).symm

theorem aux_eq_lem_5002 (hj : E.AuxNs177 L t j) (V : ValuationSubring F) :
    aux_sym_8248 t E V = ringHomComapDef_5 j.σ V (aux_sym_8248 t E (V.comap (j.σ : F →+* F))) := by
  rw [aux_sym_8248, aux_sym_8248, eq_of_ring_hom_comap_lem_2, eq_of_ring_hom_comap_lem_7, aux_eq_lem_13376, ring_hom_comap_eq_lem_5, j.comm, hj.base]

theorem ring_hom_comap_eq_lem_4 (hj : E.AuxNs177 L t j) (V : ValuationSubring F) :
    E.l.sup V.valuation = ringHomComapDef_5 j.σ V (E.l.sup (V.comap (j.σ : F →+* F)).valuation) := by
  rw [eq_of_ring_hom_finset_lem_5]
  exact Finset.sup_congr rfl fun q hq => by rw [ring_hom_comap_eq_lem_5, hj.l q hq]

theorem aux_eq_lem_16543 (hj : E.AuxNs177 L t j) (V : ValuationSubring F) (i : Fin ρ) :
    E.aux_sym_260 V i = j.σ (E.aux_sym_260 (V.comap (j.σ : F →+* F)) i) := by
  simp only [Ext.aux_sym_260, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hj.x]
  split_ifs <;> simp [hj.h]

theorem ring_hom_comap_of_valuation_lem {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) {V : ValuationSubring F}
    (hV : AuxNs1608 b V) : AuxNs1608 b' (V.comap (j.σ : F →+* F)) := fun a ha => by
  rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
  exact hV _ (h a ▸ ha)

end h_step_29958

section AuxNs4456

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : AuxNs1877 Ω F F}

theorem aux_eq_lem_3768 {ρ : ℕ} (a : F) (e : Fin ρ → Ω) : auxDef_889 j ρ (a • up F e) = j.σ a • up F (j.τ ∘ e) := by
  ext i <;> simp [auxDef_889, up, j.comm]

theorem aux_lem_6229 (hj : E.AuxNs177 L t j) {n : ℕ} {d : Finset (AuxNs5020 Ω F ρ)} (h : aux_sym_7570 E n d) :
    aux_sym_7570 E n (d.image (AuxNs5020.aux_sym_192 j)) := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [AuxNs5020.aux_sym_192] using hc⟩
  · rw [eq_of_finset_lem_357, eq_top_iff]
    intro v _
    have hT : ∀ (c : Ω) (m : Fin ρ → Ω), ringHomDef_102 j.τ ρ (c • m) = j.τ c • ringHomDef_102 j.τ ρ m := fun c m => by
      ext; simp [ringHomDef_102]
    have e : ringHomDef_102 j.τ ρ (j.τ.symm ∘ v) = v := by ext; simp [ringHomDef_102]
    exact submodule_subset_lem (fun c : Ω => j.τ c) (ringHomDef_102 j.τ ρ) hT (aux_sym_4847 d : Set (Fin ρ → Ω))
      ⟨j.τ.symm ∘ v, by rw [h.base.2]; trivial, e⟩
  · have hV' : ∀ a, algebraMap Ω F a ∈ V.comap (j.σ : F →+* F) := fun a => by
      rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
      exact hV _
    obtain ⟨h1, h2, h3⟩ := h.sec _ hV'
    refine ⟨?_, ?_, ?_⟩
    · rw [ring_hom_comap_eq_of_finset_lem, ring_hom_comap_eq_lem_4 hj, ← eq_of_ring_hom_comap_lem_2, ← eq_of_ring_hom_comap_lem_2, h1]
    · rw [aux_eq_lem_12904, ring_hom_comap_eq_lem_4 hj, ← eq_of_ring_hom_comap_lem_2, ← eq_of_ring_hom_comap_lem_2, h2]
    · intro i hi k
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
      have := (iff_of_ring_hom_comap_lem_2 j.σ V _ _).2 (h3 i₀ hi₀ k)
      rw [ring_hom_comap_eq_lem_5, ← ring_hom_comap_eq_of_finset_lem] at this
      simpa [AuxNs5020.aux_sym_192, aux_eq_lem_16543 hj V k, map_sub, map_mul] using this

theorem of_valuation_ring_hom_lem_2 (hj : E.AuxNs177 L t j) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a))
    {d : Finset (AuxNs5020 Ω F ρ)} {V : ValuationSubring F} (hF : AuxNs3805 t E b' d (V.comap (j.σ : F →+* F))) :
    AuxNs3805 t E b (d.image (AuxNs5020.aux_sym_192 j)) V := by
  obtain ⟨u, x, s, hu, hx, hs, hvu, hxV, ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, aux_sym_2720⟩, heq⟩ := hF
  refine ⟨j.σ u, j.σ x, j.σ s, by simpa using hu, by simpa using hx, by simpa using hs, ?_,
    ValuationSubring.mem_comap.1 hxV, ⟨j.τ ∘ (c • p₀), (iff_of_valuation_nnreal_lem_4 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [eq_of_finset_lem_357]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, j.σ ∘ w, ?_⟩, ?_⟩
  · rw [← ring_hom_comap_eq_lem_5, hvu, ring_hom_comap_eq_of_finset_lem]
  · rw [eq_of_finset_lem_385, submodule_eq_lem_13 (ringHomComapDef j V) (auxDef_889 j ρ) (eq_of_ring_hom_comap_lem_3 j V) aux_sym_2720, Set.image_union, Set.image_insert_eq,
      Set.image_singleton, Set.image_image, aux_eq_lem_76 h d, Set.image_image]
    simp only [aux_eq_lem_3768, map_div₀]
    rfl
  · have := congrArg (ringHomComapDef_5 j.σ V) heq
    rw [eq_of_ring_hom_comap_lem, eq_of_ring_hom_comap_lem, eq_of_ring_hom_comap_lem_2, eq_of_ring_hom_comap_lem_2, ring_hom_comap_eq_lem_5, ring_hom_comap_eq_lem_5, ← aux_eq_lem_5002 hj, ← ring_hom_comap_eq_lem_4 hj, map_mul] at this
    exact this

theorem aux_eq_lem_5907 (hj : E.AuxNs177 L t j) (g : aux_sym_5458 F ρ) : aux_sym_7793 E.κ (auxDef_889 j ρ g) = auxDef_4935 j (aux_sym_7793 E.κ g) := by
  ext <;> simp [aux_sym_7793, auxDef_889, auxDef_4935, map_sum, Algebra.smul_def, j.comm, hj.κ]

theorem aux_eq_lem_12707 (hj : E.AuxNs177 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) (s f : F) :
    auxDef_4935 j (s • aux_decl_102 E.a E.X.D f) = j.σ s • aux_decl_102 E.a E.X.D (j.σ f) := by
  ext <;> simp [auxDef_4935, aux_decl_102, hj.a, hD, map_div₀]

theorem of_ring_hom_finset_lem_4 (hj : E.AuxNs177 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {d : Finset (AuxNs5020 Ω F ρ)}
    {V : ValuationSubring F} (hL : submoduleDef_63 E d (V.comap (j.σ : F →+* F))) : submoduleDef_63 E (d.image (AuxNs5020.aux_sym_192 j)) V := by
  intro i hi
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
  have h1 := submodule_subset_lem (ringHomComapDef j V) (auxDef_4935 j) (eq_of_ring_hom_comap_lem_4 j V) _ ⟨_, hL i₀ hi₀, rfl⟩
  have e : (AuxNs5020.aux_sym_192 j i₀).g = auxDef_889 j ρ i₀.g := rfl
  rw [e, aux_eq_lem_5907 hj]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hi', _, Finset.mem_image_of_mem _ hi'', aux_eq_lem_12707 hj hD _ _⟩

theorem of_finset_lem_54 (hj : E.AuxNs177 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {b b' : aux_sym_3292 L t}
    (hm : b.AuxNs3684 j.τ b') {n : ℕ} {d : Finset (AuxNs5020 Ω F ρ)} (hF : AuxNs781 L t E n b'.1 d) :
    AuxNs781 L t E n b.1 (d.image (AuxNs5020.aux_sym_192 j)) := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  refine ⟨aux_lem_6229 hj hF.adm, fun V hV => of_valuation_ring_hom_lem_2 hj h (hF.aux_sym_3124 _ (ring_hom_comap_of_valuation_lem h hV)),
    fun V hV => of_ring_hom_finset_lem_4 hj hD (hF.log _ (ring_hom_comap_of_valuation_lem h hV)), ?_⟩
  obtain ⟨c, hc⟩ := hF.fld_1326
  refine ⟨c, ?_⟩
  rw [aux_eq_lem_76 h]
  rintro _ ⟨v, aux_sym_6589, rfl⟩
  have := hc v aux_sym_6589
  rw [h, map_mul, map_sub, hj.base, hj.const, ← eq_of_ring_hom_lem_416 j.τ _ _ hj.κ] at this
  exact this

theorem of_finset_lem_394 (hj : E.AuxNs177 L t j) {b b' : aux_sym_3292 L t} (hm : b.AuxNs3684 j.τ b') {d : Finset (AuxNs5020 Ω F ρ)}
    {z y : ℝ} (hP : matrixDetSubmoduleDef_4 E b'.1 d z y) : matrixDetSubmoduleDef_4 E b.1 (d.image (AuxNs5020.aux_sym_192 j)) z y := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  obtain ⟨m, m', h1, h2, h3, h4⟩ := hP
  have aux_sym_6395 : ∀ M : Matrix (Fin ρ) (Fin ρ) Ω, (M.map j.τ).det = j.τ M.det := fun M => by
    rw [RingEquiv.map_det]; rfl
  refine ⟨m.map j.τ, m'.map j.τ, ?_, fun k => ⟨(iff_of_valuation_nnreal_lem_4 h d _).2 (h2 k).1, fun a => ?_⟩, ?_, ?_⟩
  · rw [aux_eq_lem_76 h]
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    have : Set.range (m.map j.τ) = (j.τ ∘ ·) '' Set.range m := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨m k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [this, submodule_iff_of_valuation_ring_hom_lem j.τ h]
    exact h1 v aux_sym_6589
  · have e : m'.map j.τ k = j.τ ∘ m' k := rfl
    rw [e, eq_of_matrix_ring_hom_lem_9 j.τ E.Ξ hj.Ξ, ← h]
    exact (h2 k).2 a
  · rw [aux_sym_6395]
    exact (map_ne_zero _).2 h3
  · rw [aux_sym_6395, aux_sym_6395, ← h, ← h]
    exact h4

end AuxNs4456

end AuxNs5317

open AuxNs5317 in
theorem aux_sym_3959 : auxDef_7440 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d hm
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (k.form.fld_695 Ω F E.X j hj.x).1
  exact ⟨of_finset_lem_54 hj hD hm, fun z y hP => of_finset_lem_394 hj hm hP⟩

end aux_sym_5167.AuxNs6225.AuxNs18
