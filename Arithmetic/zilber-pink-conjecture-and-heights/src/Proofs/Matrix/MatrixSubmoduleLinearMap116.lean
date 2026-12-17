import Proofs.Matrix.MatrixSubmoduleLinearMapIff9

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.MatrixSubmoduleNs
open Matrix Complex AuxNs383 Finset aux_sym_2281.B aux_sym_2281.MatrixTraceNs10 aux_sym_2281.MatrixSubmoduleNs13
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_9137 aux_sym_5787 aux_sym_179 AuxNs1940)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem of_subgroup_lem_5 {G ι : Type} [Group G] [Finite ι] (Λ : Subgroup G) (κ : G → ι) (h : ∀ a b, κ a = κ b → a⁻¹ * b ∈ Λ) :
    Λ.FiniteIndex := by
  have : Finite (G ⧸ Λ) := Finite.of_injective (fun q => κ q.out) fun p q e => by
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem aux_lem_739 {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = D * q i := by
  have := Fintype.ofFinite ι
  choose k hk using fun p => dvd_prod_of_mem (fun p => (q p).den) (mem_univ p)
  refine ⟨_, fun i => k i * (q i).num, prod_pos fun p (_ : p ∈ univ) => (q p).den_pos, fun i => ?_⟩
  rw [hk i, Int.cast_mul, ← Rat.mul_den_eq_num]
  push_cast
  ring

section
variable (R : Type) [CommRing R]
def aux_sym_7081 : aux_sym_5458 g →* AuxNs196 g R := (Int.castRingHom R).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)
def aux_sym_4629 (δ : aux_sym_5458 g) : AuxNs196 g R →ₗ[R] AuxNs196 g R := .mulRight R (aux_sym_7081 R δ⁻¹) ∘ₗ .mulLeft R (aux_sym_7081 R δ)
variable {R}
theorem aux_eq_lem_10201 (δ : aux_sym_5458 g) : aux_sym_7081 R δ⁻¹ * aux_sym_7081 R δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem aux_eq_lem_2787 (δ : aux_sym_5458 g) : aux_sym_7081 R δ * aux_sym_7081 R δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem aux_eq_lem_3197 (δ : aux_sym_5458 g) (Y : AuxNs196 g R) : aux_sym_4629 R δ Y = aux_sym_7081 R δ * Y * aux_sym_7081 R δ⁻¹ := rfl
theorem aux_eq_lem_13811 (Y : AuxNs196 g R) : aux_sym_4629 R 1 Y = Y := by rw [aux_eq_lem_3197, inv_one, map_one, one_mul, mul_one]
theorem aux_eq_lem_9440 (a b : aux_sym_5458 g) (Y : AuxNs196 g R) : aux_sym_4629 R (a * b) Y = aux_sym_4629 R a (aux_sym_4629 R b Y) := by
  simp only [aux_eq_lem_3197, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem aux_lem_9174 (a : aux_sym_5458 g) (Y : AuxNs196 g R) : aux_sym_4629 R a⁻¹ (aux_sym_4629 R a Y) = Y ∧ aux_sym_4629 R a (aux_sym_4629 R a⁻¹ Y) = Y :=
  ⟨by rw [← aux_eq_lem_9440, inv_mul_cancel, aux_eq_lem_13811], by rw [← aux_eq_lem_9440, mul_inv_cancel, aux_eq_lem_13811]⟩
theorem aux_lem_9933 (δ : aux_sym_5458 g) (Y Z : AuxNs196 g R) : aux_sym_4629 R δ (Y * Z) = aux_sym_4629 R δ Y * aux_sym_4629 R δ Z := by
  simp only [aux_eq_lem_3197, mul_assoc]
  rw [← mul_assoc (aux_sym_7081 R δ⁻¹), aux_eq_lem_10201, one_mul]
end

theorem aux_eq_lem_13858 (δ : aux_sym_5458 g) : toR (aux_sym_7081 ℚ δ) = aux_sym_7081 ℝ δ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_2889 (δ : aux_sym_5458 g) (A : AuxNs196 g ℚ) : toR (aux_sym_4629 ℚ δ A) = aux_sym_4629 ℝ δ (toR A) := by
  have t : ∀ A B : AuxNs196 g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [aux_eq_lem_3197, t, t, aux_eq_lem_13858, aux_eq_lem_13858, aux_eq_lem_3197]
theorem aux_eq_lem_13220 (aux_sym_1247 : AuxNs459) (δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    aux_sym_47 δ.1 τ ∈ aux_sym_5808 g ∧ aux_sym_822 (aux_sym_47 δ.1 τ) = aux_sym_4629 ℝ δ (aux_sym_822 τ) := by
  obtain ⟨a, b, -⟩ := ((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 δ).1).2 τ h
  rw [(aux_sym_1247 g).1, b, show toR (aux_sym_345 δ.1) = aux_sym_7081 ℝ δ from aux_eq_lem_13858 δ, inv_eq_left_inv (aux_eq_lem_10201 δ)]
  exact ⟨a, rfl⟩

theorem nz {𝔥 : Lie g} {δ : aux_sym_5458 g} (h : δ ∈ aux_sym_1148 𝔥) : ∀ Y ∈ aux_sym_4713 𝔥, aux_sym_4629 ℝ δ Y ∈ aux_sym_4713 𝔥 := by
  refine Subgroup.closure_induction (p := fun δ _ => ∀ Y ∈ aux_sym_4713 𝔥, aux_sym_4629 ℝ δ Y ∈ aux_sym_4713 𝔥)
    (fun δ h Y y => (Submodule.span_le (p := (aux_sym_4713 𝔥).comap (aux_sym_4629 ℝ δ))).2 ?_ y) (fun Y y => by rwa [aux_eq_lem_13811])
    (fun a b _ _ ha hb Y y => by rw [aux_eq_lem_9440]; exact ha _ (hb _ y)) (fun a _ ha Y y => ?_) h
  · rintro _ ⟨A, a, rfl⟩
    obtain ⟨B, b, e⟩ := h A a
    refine Submodule.subset_span ⟨B, b, (Eq.trans ?_ (congrArg (· * aux_sym_7081 ℝ δ⁻¹) e).symm)⟩
    change _ = _ * aux_sym_7081 ℝ δ * aux_sym_7081 ℝ δ⁻¹
    rw [mul_assoc, aux_eq_lem_2787, mul_one]
  · obtain ⟨Z, e⟩ := (LinearMap.injective_iff_surjective (f := (aux_sym_4629 ℝ a).restrict ha)).1 (fun Z Z' e => Subtype.ext
      ((aux_lem_9174 a Z.1).1.symm.trans ((congrArg (aux_sym_4629 ℝ a⁻¹) (congrArg Subtype.val e)).trans (aux_lem_9174 a Z'.1).1))) ⟨Y, y⟩
    rw [← show aux_sym_4629 ℝ a Z.1 = Y from congrArg Subtype.val e, (aux_lem_9174 a _).1]
    exact Z.2

variable (c : aux_sym_280 L J₀ g m)
def aux_sym_3505 (δ : aux_sym_5458 g) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x w, ∃ w', aux_sym_4629 ℝ δ (aux_sym_3178 ℝ c x + aux_sym_10856 ℝ c w) = aux_sym_3178 ℝ c (M *ᵥ x) + aux_sym_10856 ℝ c w'

variable {c} (h₀ : J₀ ∈ aux_sym_8060 L) {a b : aux_sym_5458 g} {M M' : Matrix (Fin n) (Fin n) ℝ}
theorem aux_lem_19186 : aux_sym_3505 c 1 1 := fun x w => ⟨w, by rw [aux_eq_lem_13811, one_mulVec]⟩
theorem aux_lem_6207 (h : aux_sym_3505 c a M) (k : aux_sym_3505 c b M') : aux_sym_3505 c (a * b) (M * M') := fun x w => by
  obtain ⟨w', e⟩ := k x w
  rw [aux_eq_lem_9440, e, ← mulVec_mulVec]
  exact h _ _
include h₀
theorem aux_eq_lem_11082 (h : aux_sym_3505 c a M) (k : aux_sym_3505 c a M') : M = M' := aux_lem_10768 fun _ x => congrArg _ <|
  let ⟨w, e⟩ := h x 0
  let ⟨w', e'⟩ := k x 0
  aux_eq_lem_14169 c h₀ (aux_lem_13279 c w) (aux_lem_13279 c w') (e.symm.trans e')
theorem aux_lem_25746 (z : a ∈ aux_sym_1148 c.aux_sym_260) (h : aux_sym_3505 c a M) (i : M' * M = 1) : aux_sym_3505 c a⁻¹ M' := fun x w => by
  obtain ⟨y, w', e⟩ := (aux_lem_33201 c _).1 (nz (inv_mem z) _ ((aux_lem_33201 c _).2 ⟨x, w, rfl⟩))
  obtain ⟨w'', e'⟩ := h y w'
  rw [← e, (aux_lem_9174 a _).2] at e'
  exact ⟨w', by rw [e, aux_eq_lem_14169 c h₀ (aux_lem_13279 c w) (aux_lem_13279 c w'') e', mulVec_mulVec, i, one_mulVec]⟩
theorem aux_eq_lem_3035 (h : aux_sym_3505 c a M) (x : Fin n → ℝ) : M * ad L ℝ x = ad L ℝ (M *ᵥ x) * M := aux_lem_10768 fun _ y => congrArg _ (by
  obtain ⟨w, e⟩ := h x 0
  obtain ⟨w', e'⟩ := h y 0
  obtain ⟨w'', e''⟩ := h (ad L ℝ x *ᵥ y) 0
  rw [map_zero, add_zero, ← aux_eq_lem_2687 c x y 0 0, map_sub, aux_lem_9933, aux_lem_9933, e, e', aux_eq_lem_2687, mulVec_mulVec, mulVec_mulVec] at e''
  exact aux_eq_lem_14169 c h₀ (aux_lem_13279 c w'') (fun _ => Commute.zero_left _) (e''.symm.trans (add_zero _).symm))
theorem aux_lem_25202 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (p : auxDef_2992) (h : aux_sym_3505 c a M) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (o : c.aux_sym_9773 τ x) :
    c.aux_sym_9773 (aux_sym_47 a.1 τ) (M *ᵥ x) := by
  obtain ⟨s, e⟩ := aux_eq_lem_13220 aux_sym_1247 a o.1.1
  obtain ⟨w, e'⟩ := h ((2 : ℝ) • x) c.t
  rw [map_smul, ← aux_eq_lem_5116, ← o.2, ← e] at e'
  obtain ⟨y, -, o'⟩ := p g n m L J₀ c h₀ _ ((aux_lem_9343 l1 s).2 ((aux_lem_33201 c _).2 ⟨_, _, e'⟩))
  rw [o'.2, aux_eq_lem_5116, ← map_smul, mulVec_smul] at e'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (aux_eq_lem_14169 c h₀ (aux_lem_13279 c _) (aux_lem_13279 c w) e') ▸ o'
theorem aux_eq_lem_9725 (z : a ∈ aux_sym_1148 c.aux_sym_260) (w : Fin m → ℝ) : ∃ w', aux_sym_4629 ℝ a (aux_sym_10856 ℝ c w) = aux_sym_10856 ℝ c w' := by
  obtain ⟨y, w', e⟩ := (aux_lem_33201 c _).1 (nz z _ ((aux_lem_33201 c _).2 ⟨0, w, rfl⟩))
  rw [map_zero, zero_add] at e
  have : 0 = y := aux_eq_lem_14169 c h₀ (fun u => by
    obtain ⟨u', v, f⟩ := (aux_lem_33201 c _).1 (nz (inv_mem z) _ ((aux_lem_33201 c _).2 ⟨u, 0, rfl⟩))
    rw [map_zero, add_zero] at f
    rw [← (aux_lem_9174 a (aux_sym_3178 ℝ c u)).2, f]
    exact (aux_lem_9933 _ _ _).symm.trans ((congrArg _ ((aux_lem_13279 c w u').add_right (aux_lem_23420 c w v)).eq).trans (aux_lem_9933 _ _ _)))
    (aux_lem_13279 c w') (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans e)
  exact ⟨w', by rw [e, ← this, map_zero, zero_add]⟩

variable (c) in
theorem matrix_lt_lem_3 (aux_sym_2187 : aux_sym_6390) : ∃ N : ℕ, 0 < N ∧ ∀ a ∈ aux_sym_1148 c.aux_sym_260, AuxNs1940 N a.1 1 →
    ∃ X : Matrix (Fin n) (Fin n) ℤ, aux_sym_3505 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π, hπ⟩ := aux_eq_lem_11092 (R := ℚ) c h₀
  obtain ⟨D, k, aux_sym_1531, hk⟩ := aux_lem_739 fun p : Fin n × aux_sym_6975 g × aux_sym_6975 g => c.ρ p.1 p.2.1 p.2.2
  obtain ⟨E, l, aux_sym_5432, hl⟩ := aux_lem_739 fun p : Fin n × aux_sym_6975 g × aux_sym_6975 g => π (single p.2.1 p.2.2 1) p.1
  refine ⟨E * D, mul_pos aux_sym_5432 aux_sym_1531, fun a z h => ?_⟩
  choose V hV using h
  let q : AuxNs196 g ℤ →+* AuxNs196 g ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : ∀ (W : AuxNs196 g ℤ) i, ∃ s : ℤ, (s : ℚ) = E * π (q W) i := fun W i => ⟨∑ r, ∑ t, W r t * l (i, r, t), by
    rw [matrix_eq_sum_single (q W)]
    simp only [map_sum, Finset.sum_apply, mul_sum, Int.cast_sum, Int.cast_mul, hl]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    rw [show single r t (q W r t) = (W r t : ℚ) • single r t 1 by rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩
  choose s hs using h1
  have h2 : ∀ j, ∃ W, aux_sym_4629 ℚ a (c.ρ j) = c.ρ j + (E : ℚ) • q W := fun j => by
    refine ⟨(of V * of (fun r t => k (j, r, t)) - of (fun r t => k (j, r, t)) * of V) * a⁻¹.1, ?_⟩
    have e1 : q (of fun r t => k (j, r, t)) = (D : ℚ) • c.ρ j := Matrix.ext fun r t => hk (j, r, t)
    have e2 : aux_sym_7081 ℚ a = 1 + (E * D : ℚ) • q (of V) := by
      rw [← sub_eq_iff_eq_add', ← map_one q]
      refine (map_sub q a.1 1).symm.trans (Matrix.ext fun r t => (congrArg (Int.cast : ℤ → ℚ) (hV r t)).trans ?_)
      simp [q]
    have aux_sym_7858 : aux_sym_4629 ℚ a (c.ρ j) = c.ρ j + (aux_sym_7081 ℚ a * c.ρ j - c.ρ j * aux_sym_7081 ℚ a) * aux_sym_7081 ℚ a⁻¹ := by
      rw [sub_mul, mul_assoc (c.ρ j), aux_eq_lem_2787, mul_one, add_sub_cancel, aux_eq_lem_3197]
    rw [aux_sym_7858, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = aux_sym_7081 ℚ a⁻¹ from rfl]
    generalize aux_sym_7081 ℚ a⁻¹ = b
    rw [e2]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have r : ∀ j, c.ρ j = aux_sym_3178 ℚ c (Pi.single j 1) + aux_sym_10856 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, aux_sym_3178, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (X : Fin n → ℤ) (w : Fin m → ℝ), aux_sym_4629 ℝ a (toR (c.ρ j)) = aux_sym_3178 ℝ c (fun i => X i) + aux_sym_10856 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (aux_iff_lem_1141 c _).1 ((((aux_sym_2187 g).2.2 c.aux_sym_260).2.1 (aux_sym_4629 ℚ a (c.ρ j))).1 (by
      rw [aux_eq_lem_2889]
      exact nz z _ (Submodule.subset_span ⟨_, (aux_iff_lem_1141 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    obtain ⟨W, hW⟩ := h2 j
    have f := congrArg π (hW.symm.trans e)
    rw [hπ, map_add, map_smul, (congrArg π (r j)).trans (hπ _ _)] at f
    have : ∀ i, ∃ X : ℤ, (X : ℚ) = y i := fun i => ⟨Pi.single (M := fun _ => ℤ) j 1 i + s W i, by
      rw [← f, Int.cast_add, hs]
      simp [Pi.single_apply]⟩
    choose X hX using this
    refine ⟨X, fun i => w i, ?_⟩
    rw [← aux_eq_lem_2889, e, aux_eq_lem_1742, aux_eq_lem_799, aux_eq_lem_15426]
    simp only [← hX, Rat.cast_intCast]
  choose X w hX using h3
  refine ⟨(of X)ᵀ, fun x v => ?_⟩
  obtain ⟨v', e⟩ := aux_eq_lem_9725 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : (of X)ᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X j i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show aux_sym_3178 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem aux_lem_2494 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (p : auxDef_2992) (o : auxDef_3747) (z : a ∈ aux_sym_1148 c.aux_sym_260) {γ : GL (Fin n) ℤ} (h : aux_sym_3505 c a (aux_sym_7426 ℝ γ)) :
    auxDef_4889 L J₀ γ := by
  have k : ∀ {a M}, aux_sym_3505 c a M → ∀ x ∈ aux_sym_94 L J₀, M *ᵥ x ∈ aux_sym_94 L J₀ := fun h x d =>
    (o g n m L J₀ c h₀ x d).elim fun _ v => aux_mem_lem_903 p h₀ (aux_lem_25202 h₀ l1 aux_sym_1247 p h v)
  refine ⟨fun x => Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_, Set.Subset.antisymm ?_ fun x d =>
    ⟨_, k (aux_lem_25746 h₀ z h (aux_eq_lem_10532 γ).2) x d, ?_⟩⟩
  · have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.castRingHom ℝ) = ad L ℝ fun i => y i := fun y => by
      ext p q
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).trans (Eq.trans ?_ (Matrix.map_mul (f := Int.castRingHom ℝ)).symm)
    rw [mp, mp]
    refine (aux_eq_lem_3035 h₀ h _).trans (congrArg (ad L ℝ · * aux_sym_7426 ℝ γ) (funext fun i => ?_))
    simp [mulVec, dotProduct]
  · rintro _ ⟨x, d, rfl⟩
    exact k h x d
  · change aux_sym_7426 ℝ γ *ᵥ aux_sym_7426 ℝ γ⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]

omit h₀
theorem aux_sym_8860 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (p : auxDef_2992) (o : auxDef_3747) : auxDef_14185 := fun g n m L J₀ c h₀ Γ a ⟨_, T, hT, aux_sym_5928⟩ ha => by
  obtain ⟨N, aux_sym_3759, hN⟩ := matrix_lt_lem_3 c h₀ aux_sym_2187
  let Λ : Subgroup (aux_sym_1148 c.aux_sym_260) :=
    { carrier := {δ | ∃ γ ∈ Γ, aux_sym_3505 c δ.1 (aux_sym_7426 ℝ γ)}
      one_mem' := ⟨1, one_mem _, by rw [aux_eq_lem_9070]; exact aux_lem_19186⟩
      mul_mem' := fun ⟨γ, a, h⟩ ⟨γ', b, k⟩ => ⟨_, mul_mem a b, by rw [aux_eq_lem_4990]; exact aux_lem_6207 h k⟩
      inv_mem' := fun {δ} ⟨γ, a, h⟩ => ⟨_, inv_mem a, aux_lem_25746 h₀ δ.2 h (aux_eq_lem_10532 γ).2⟩ }
  let red : aux_sym_1148 c.aux_sym_260 → AuxNs196 g (ZMod N) := fun δ => aux_sym_7081 (ZMod N) δ.1
  have H0 : ∀ u v, red u = red v → ∃ X : Matrix (Fin n) (Fin n) ℤ, aux_sym_3505 c (u⁻¹ * v).1 (X.map (Int.cast : ℤ → ℝ)) :=
    fun u v e => hN _ (u⁻¹ * v).2 fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun
      (show aux_sym_7081 (ZMod N) 1 = aux_sym_7081 (ZMod N) (u.1⁻¹ * v.1) by
        rw [map_mul, map_one, ← show aux_sym_7081 (ZMod N) u.1 = aux_sym_7081 (ZMod N) v.1 from e, aux_eq_lem_10201]) i) j)
  have H : ∀ u v, red u = red v → ∃ (γ : GL (Fin n) ℤ) (t : T), aux_sym_3505 c (u⁻¹ * v).1 (aux_sym_7426 ℝ γ) ∧ t.1⁻¹ * γ ∈ Γ := fun u v e => by
    obtain ⟨X, hX⟩ := H0 u v e
    obtain ⟨X', hX'⟩ := H0 v u e.symm
    have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ))
      ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans ((aux_eq_lem_11082 h₀ (aux_lem_6207 hX hX') (by
        rw [← Subgroup.coe_mul, show u⁻¹ * v * (v⁻¹ * u) = 1 by group]; exact aux_lem_19186)).trans aux_eq_lem_9070.symm))
    let γ : GL (Fin n) ℤ := ⟨X, X', i, mul_eq_one_comm.1 i⟩
    obtain ⟨t, ht, k⟩ := aux_sym_5928 γ (aux_lem_2494 h₀ l1 aux_sym_1247 p o (u⁻¹ * v).2 hX)
    exact ⟨γ, ⟨t, ht⟩, hX, k⟩
  choose γ t h1 h2 using fun v => H (Function.invFun red (red v)) v (Function.invFun_eq ⟨v, rfl⟩)
  have := hT.to_subtype
  have : NeZero N := ⟨aux_sym_3759.ne'⟩
  refine ⟨Λ, of_subgroup_lem_5 Λ (fun v => (red v, t v)) fun u v e => ⟨(γ u)⁻¹ * γ v, ?_, ?_⟩, fun δ ⟨γ, b, h⟩ => ⟨⟨γ, b⟩, fun τ d => ?_⟩⟩
  · have := mul_mem (inv_mem (h2 u)) (h2 v)
    rwa [show t u = t v from congrArg Prod.snd e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · have := aux_lem_6207 (aux_lem_25746 h₀ (Subtype.prop _) (h1 u) (aux_eq_lem_10532 _).2) (h1 v)
    rwa [show red u = red v from congrArg Prod.fst e, ← aux_eq_lem_4990, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · obtain ⟨x, -, v⟩ := p g n m L J₀ c h₀ τ d
    have v1 := ha ⟨γ, b⟩ τ x v
    have v2 := aux_lem_25202 h₀ l1 aux_sym_1247 p h v
    exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end aux_sym_2281.MatrixSubmoduleNs
