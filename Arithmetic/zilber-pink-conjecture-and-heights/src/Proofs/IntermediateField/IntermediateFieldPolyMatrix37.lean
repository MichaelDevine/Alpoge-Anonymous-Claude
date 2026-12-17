import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
variable {n m r : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

abbrev aux_sym_5908 := ℂ ≃+* ℂ
def aux_sym_4629 : aux_sym_5908 := starRingAut
theorem aux_lem_18036 (a : ℂ) : aux_sym_4629 a = star a := rfl
variable (L) in
def B : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ := LinearMap.mk₂ ℂ (fun x y => ad L ℂ x *ᵥ y) (fun x y z => by rw [aux_sym_5935, add_mulVec])
  (fun c x y => by rw [aux_sym_8511, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
def S (σ : aux_sym_5908) : aux_sym_3583 n ℂ →ₛₗ[σ.toRingHom] aux_sym_3583 n ℂ :=
  ⟨⟨fun x => σ ∘ x, fun _ _ => funext fun _ => map_add σ _ _⟩, fun _ _ => funext fun _ => map_mul σ _ _⟩
def AuxStruct101 (E : IntermediateField ℚ ℂ) (x : aux_sym_3583 n ℂ) : Prop := ∀ k, x k ∈ E
def aux_sym_360 (E : IntermediateField ℚ ℂ) (σ ρ : aux_sym_5908) : Prop := ∀ a ∈ E, star a = a → σ a = ρ a
section
variable (σ ρ : aux_sym_5908) (x y z : aux_sym_3583 n ℂ)
theorem complex_eq_lem_416 : B L x y = ad L ℂ x *ᵥ y := rfl
theorem aux_sym_144 : B L x y = -B L y x := aux_eq_lem_10312 x y
theorem aux_lem_12035 : B L x x = 0 := aux_sym_6513 x
theorem aux_sym_7980 : B L x (B L y z) = B L (B L x y) z + B L y (B L x z) := aux_sym_211 x y z
theorem eq_of_complex_lem_864 (c : ℂ) : S σ (c • x) = σ c • S σ x := funext fun _ => map_mul σ _ _
theorem aux_eq_lem_8101 : S σ (B L x y) = B L (S σ x) (S σ y) := funext fun i =>
  show σ ((ad L ℂ x *ᵥ y) i) = (ad L ℂ (σ ∘ x) *ᵥ σ ∘ y) i by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem eq_of_matrix_complex_lem_243 (M : Matrix (Fin m) (Fin n) ℂ) : S σ (M *ᵥ x) = M.map σ *ᵥ S σ x := funext fun i =>
  show σ ((M *ᵥ x) i) = (M.map σ *ᵥ σ ∘ x) i by simp [mulVec, dotProduct]
theorem aux_eq_lem_10052 : S σ (S ρ x) = S (ρ.trans σ) x := rfl
theorem aux_eq_lem_4070 : S σ.symm (S σ x) = x := funext fun _ => σ.symm_apply_apply _
theorem aux_eq_lem_4214 : S σ (S σ.symm x) = x := funext fun _ => σ.apply_symm_apply _
theorem aux_eq_lem_9623 : S aux_sym_4629 (S aux_sym_4629 x) = x := funext fun _ => star_star _
theorem aux_eq_lem_7416 (y : aux_sym_3583 n ℝ) : S aux_sym_4629 (aux_sym_135 y) = aux_sym_135 y := funext fun _ => conj_ofReal _
theorem aux_eq_lem_7569 (u v : aux_sym_3583 n ℝ) : aux_sym_135 (ad L ℝ u *ᵥ v) = B L (aux_sym_135 u) (aux_sym_135 v) := by rw [complex_eq_lem_416, complex_eq_lem_106, eq_of_matrix_lem_759]
theorem aux_injective_lem_170 : Function.Injective (aux_sym_135 (n := n)) := fun _ _ e => funext fun i => ofReal_injective (congrFun e i)
variable {σ ρ x y z}
theorem aux_ne_zero_lem_852 (h : x ≠ 0) : S σ x ≠ 0 := fun e => h (by rw [← aux_eq_lem_4070 σ x, e, map_zero])
theorem aux_lem_29 (h : S aux_sym_4629 x = x) : ∃ y, aux_sym_135 y = x := ⟨fun i => (x i).re, funext fun i => conj_eq_iff_re.1 (congrFun h i)⟩
theorem AuxStruct101.congr (h : AuxStruct101 E x) (a : ∀ a ∈ E, ρ a = σ a) : S ρ x = S σ x := funext fun k => a _ (h k)
theorem AuxStruct101.conj (h : AuxStruct101 E x) (a : ∀ a ∈ E, ρ a = star (σ a)) : S ρ x = S aux_sym_4629 (S σ x) := funext fun k => a _ (h k)
theorem AuxStruct101.aux_sym_2220 (h : AuxStruct101 E x) (cm : aux_sym_3590 E) (σ : aux_sym_5908) : S aux_sym_4629 (S σ x) = S σ (S aux_sym_4629 x) := funext fun k => (cm.2.2 σ _ (h k)).2.symm
theorem AuxStruct101.add (h : AuxStruct101 E x) (h' : AuxStruct101 E y) : AuxStruct101 E (x + y) := fun k => add_mem (h k) (h' k)
theorem AuxStruct101.smul {c : ℂ} (a : c ∈ E) (h : AuxStruct101 E x) : AuxStruct101 E (c • x) := fun k => mul_mem a (h k)
theorem AuxStruct101.aux_sym_1028 (h : AuxStruct101 E x) (h' : AuxStruct101 E y) : AuxStruct101 E (B L x y) := fun i =>
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun k _ => mul_mem (by
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun l _ => mul_mem (h l) (intCast_mem E _)) (h' k)
theorem aux_eq_lem_13209 {J : aux_sym_3583 n ℝ} {μ : ℤ} (h : B L (aux_sym_135 J) x = (I * μ) • x) : B L (aux_sym_135 J) (S aux_sym_4629 x) = (I * (-μ : ℤ)) • S aux_sym_4629 x := by
  rw [← aux_eq_lem_7416 J, ← aux_eq_lem_8101, h, eq_of_complex_lem_864, aux_lem_18036]; simp
theorem aux_eq_lem_5759 {μ ν : ℤ} (h : (I * μ) • x = (I * ν) • x) (d : x ≠ 0) : μ = ν :=
  Int.cast_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ d h))
theorem aux_lem_4229 (cm : aux_sym_3590 E) {a : ℂ} (h : a ∈ E) : star a ∈ E := (cm.2.2 aux_sym_4629 a h).1
theorem aux_sym_360.symm (h : aux_sym_360 E σ ρ) : aux_sym_360 E ρ σ := fun u v w => (h u v w).symm
theorem aux_sym_360.aux_sym_105 (cm : aux_sym_3590 E) (h : aux_sym_360 E σ ρ) : (∀ a ∈ E, ρ a = σ a) ∨ ∀ a ∈ E, ρ a = star (σ a) := by
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := cm.2.1
  obtain ⟨d, d1, d2, d3⟩ : ∃ d ∈ E, d ≠ 0 ∧ star d = -d := ⟨b - star b, sub_mem aux_sym_8407 (aux_lem_4229 cm aux_sym_8407),
    fun e => aux_sym_6691 (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm), by simp⟩
  have k := h (d * d) (mul_mem d1 d1) (by simp [d3])
  have u : ∀ a ∈ E, σ a + star (σ a) = ρ a + ρ (star a) ∧ σ d * (σ a - star (σ a)) = ρ d * (ρ a - ρ (star a)) := fun a m => by
    rw [← (cm.2.2 σ a m).2, ← map_add, ← map_add, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
    exact ⟨h _ (add_mem m (aux_lem_4229 cm m)) (by simp [add_comm]), h _ (mul_mem d1 (sub_mem m (aux_lem_4229 cm m))) (by
      rw [star_mul', d3, star_sub, star_star]; ring)⟩
  have z : (2 : ℂ) * ρ d ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero ρ).2 d2)
  rw [map_mul, map_mul] at k
  refine (mul_self_eq_mul_self_iff.1 k).imp (fun e a m => mul_left_cancel₀ z ?_) fun e a m => mul_left_cancel₀ z ?_
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
end

theorem aux_sym_734 (cm : aux_sym_3590 E) : ∃ θ ∈ E, IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : aux_sym_5908, σ θ = ρ θ → aux_sym_360 E σ ρ) ∧
    ∃ T : Finset aux_sym_5908, (∀ ρ : aux_sym_5908, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  have := cm.1
  let K : IntermediateField ℚ ℂ := E ⊓ (aux_sym_4629.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField
    fun q => map_ratCast aux_sym_4629 q
  have : FiniteDimensional ℚ K := .of_injective (IntermediateField.inclusion (inf_le_left : K ≤ E)).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left)
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℤ (t : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))
  obtain ⟨N, aux_sym_3759, hN⟩ := al.exists_integral_multiple
  have t2 : star (t : ℂ) = t := t.2.2
  refine ⟨N • t, zsmul_mem t.2.1 N, hN, by rw [star_zsmul, t2], fun σ ρ e a a1 a2 => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul] at e
    have : K ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q =>
        (map_ratCast σ q).trans (map_ratCast ρ q).symm := by
      rw [← IntermediateField.lift_top ℚ K, ← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
      exact smul_right_injective ℂ aux_sym_3759 e
    exact this ⟨a1, a2⟩
  · obtain ⟨p, p1, p2⟩ := hN
    generalize N • (t : ℂ) = θ at *
    have f : (Set.range fun σ : aux_sym_5908 => σ θ).Finite := (p.rootSet_finite ℂ).subset (by
      rintro _ ⟨σ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne p1.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom θ p).trans
        ((congrArg _ p2).trans (map_zero _))))
    obtain ⟨s, hs⟩ := (Set.surjOn_image (fun σ : aux_sym_5908 => σ θ) Set.univ).exists_bijOn_subset
    have g := (f.subset (Set.image_subset_range _ s)).of_finite_image hs.2.injOn
    exact ⟨g.toFinset, fun ρ => (hs.2.surjOn ⟨ρ, trivial, rfl⟩).imp fun σ a => ⟨g.mem_toFinset.2 a.1, a.2⟩,
      fun σ a ρ b => hs.2.injOn (g.mem_toFinset.1 a) (g.mem_toFinset.1 b)⟩

section
variable {V W : Submodule ℂ (aux_sym_3583 n ℂ)} {e f : Fin r → aux_sym_3583 n ℂ} {c : Fin r → ℂ} {x y : aux_sym_3583 n ℂ} {σ ρ : aux_sym_5908}
variable (L V W) in
def aux_sym_79 : Submodule ℂ (aux_sym_3583 n ℂ) := ⨅ v ∈ V, W.comap ((B L).flip v)
theorem aux_iff_lem_929 : x ∈ aux_sym_79 L V W ↔ ∀ v ∈ V, B L x v ∈ W := by simp [aux_sym_79, Submodule.mem_iInf]
theorem aux_lem_11301 (h : W ≤ V) : Lie.Sub L (aux_sym_79 L V W) := fun x a y b => aux_iff_lem_929.2 fun v m => by
  rw [show B L (aux_sym_1028 L ℂ x y) v = _ from eq_sub_of_add_eq (aux_sym_7980 x y v).symm]
  exact sub_mem (aux_iff_lem_929.1 a _ (h (aux_iff_lem_929.1 b v m))) (aux_iff_lem_929.1 b _ (h (aux_iff_lem_929.1 a v m)))
theorem aux_sym_1508 (s : Lie.Sub L V) (h : ∀ v ∈ V, ∀ w ∈ W, B L v w ∈ W) (x : aux_sym_3583 n ℂ) : Lie.Sub L (V ⊓ W.comap (B L x)) :=
  fun u a v b => ⟨s u a.1 v b.1, show B L x (B L u v) ∈ W by
    rw [aux_sym_7980, aux_sym_144]; exact add_mem (neg_mem (h v b.1 _ a.2)) (h u a.1 _ b.2)⟩
theorem comap_lem_10 (s : Lie.Sub L V) (σ : aux_sym_5908) : Lie.Sub L (V.comap (S σ)) := fun u a v b =>
  show S σ (B L u v) ∈ V by rw [aux_eq_lem_8101]; exact s _ a _ b
theorem comap_of_linear_map_complex_lem {g : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 n ℂ} (h : ∀ u v, g (B L' u v) = B L (g u) (g v)) (s : Lie.Sub L V) :
    Lie.Sub L' (V.comap g) := fun u a v b => show g (B L' u v) ∈ V by rw [h]; exact s _ a _ b
variable (L e f) in
def aux_sym_5737 : Submodule ℂ (aux_sym_3583 n ℂ) := sInf {W | Lie.Sub L W ∧ ∀ i, e i ∈ W ∧ f i ∈ W}
theorem aux_lem_24185 : Lie.Sub L (aux_sym_5737 L e f) := fun x a y b => Submodule.mem_sInf.2 fun W h =>
  h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h)
theorem aux_mem_lem_252 (a : x ∈ aux_sym_5737 L e f) (b : y ∈ aux_sym_5737 L e f) : B L x y ∈ aux_sym_5737 L e f := aux_lem_24185 x a y b
theorem aux_mem_lem_1976 (i : Fin r) : e i ∈ aux_sym_5737 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).1
theorem aux_mem_lem_1644 (i : Fin r) : f i ∈ aux_sym_5737 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).2
theorem aux_le_lem_4531 (s : Lie.Sub L W) (h : ∀ i, e i ∈ W ∧ f i ∈ W) : aux_sym_5737 L e f ≤ W := sInf_le ⟨s, h⟩
theorem aux_lem_12184 (h : ∀ v ∈ aux_sym_5737 L e f, ∀ w ∈ W, B L v w ∈ W) (a : ∀ i, B L x (e i) ∈ W ∧ B L x (f i) ∈ W) : x ∈ aux_sym_79 L (aux_sym_5737 L e f) W :=
  aux_iff_lem_929.2 fun _ m => (aux_le_lem_4531 (aux_sym_1508 aux_lem_24185 h x) (fun i => ⟨⟨aux_mem_lem_1976 i, (a i).1⟩, aux_mem_lem_1644 i, (a i).2⟩) m).2
theorem aux_mem_lem_1558 (s : Lie.Sub L W) (h : ∀ i, S σ (e i) ∈ W ∧ S σ (f i) ∈ W) (a : x ∈ aux_sym_5737 L e f) : S σ x ∈ W := aux_le_lem_4531 (comap_lem_10 s σ) h a
theorem aux_lem_33340 : ∀ v ∈ V, ∀ w ∈ (⊥ : Submodule ℂ (aux_sym_3583 n ℂ)), B L v w ∈ (⊥ : Submodule ℂ (aux_sym_3583 n ℂ)) := fun v _ w z => by
  rw [show w = 0 from z, map_zero]; exact zero_mem _

variable (L E A e f c) in
structure AuxNs2322 : Prop where
  two : ∀ i, A i i = 2
  e0 : ∀ i, e i ≠ 0
  aux_sym_5495 : ∀ i, AuxStruct101 E (e i)
  aux_sym_2417 : ∀ i, AuxStruct101 E (f i)
  aux_sym_3644 : ∀ i, S aux_sym_4629 (e i) = c i • f i
  he : ∀ i j, B L (B L (e j) (f j)) (e i) = (A i j : ℂ) • e i
  aux_sym_2110 : ∀ i j, i ≠ j → B L (e i) (f j) = 0
variable (L E e f) in
def aux_decl_960 : Prop := ∀ σ : aux_sym_5908, aux_sym_360 E σ (.refl ℂ) ∨ ∀ i j, B L (S σ (e i)) (e j) = 0 ∧ B L (S σ (e i)) (f j) = 0
namespace AuxNs2322
variable (t : AuxNs2322 L E A e f c) (i j : Fin r)
include t
theorem aux_sym_65 : c i ≠ 0 := left_ne_zero_of_smul (t.aux_sym_3644 i ▸ aux_ne_zero_lem_852 (t.e0 i))
theorem aux_sym_1305 : f i ≠ 0 := right_ne_zero_of_smul (t.aux_sym_3644 i ▸ aux_ne_zero_lem_852 (t.e0 i))
theorem aux_decl_116 : B L (B L (e i) (f i)) (e i) = (2 : ℂ) • e i := by rw [t.he, t.two]; simp
theorem aux_sym_284 : B L (e i) (f i) ≠ 0 := fun z => smul_ne_zero two_ne_zero (t.e0 i) ((t.aux_decl_116 i).symm.trans (by rw [z]; simp))
theorem aux_decl_24 : star (c i) = c i := by
  have a : star (c i) • S aux_sym_4629 (f i) = e i := by rw [← aux_lem_18036, ← eq_of_complex_lem_864, ← t.aux_sym_3644, aux_eq_lem_9623]
  have b : star (c i) • S aux_sym_4629 (B L (e i) (f i)) = -c i • B L (e i) (f i) := by
    rw [aux_eq_lem_8101, ← map_smul, a, t.aux_sym_3644, map_smul, LinearMap.smul_apply, aux_sym_144, smul_neg, neg_smul]
  have d := congrArg (fun v => star (c i) • B L (e i) (S aux_sym_4629 v)) (t.aux_decl_116 i)
  have k := aux_sym_7980 (L := L) (B L (e i) (f i)) (e i) (f i)
  rw [aux_lem_12035, t.aux_decl_116, map_smul, LinearMap.smul_apply] at k
  beta_reduce at d
  rw [aux_eq_lem_8101, ← map_smul, ← LinearMap.smul_apply, ← map_smul, b, eq_of_complex_lem_864, t.aux_sym_3644, map_ofNat] at d
  simp only [map_smul, LinearMap.smul_apply] at d
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (t.aux_sym_65 i)) (smul_left_injective ℂ (t.aux_sym_284 i) (by
    beta_reduce; linear_combination (norm := module) (c i * c i) • k - d))
theorem sf : S aux_sym_4629 (f i) = (c i)⁻¹ • e i := by
  rw [eq_inv_smul_iff₀ (t.aux_sym_65 i), ← t.aux_decl_24, ← aux_lem_18036, ← eq_of_complex_lem_864, ← t.aux_sym_3644, aux_eq_lem_9623]
theorem aux_sym_76 : S aux_sym_4629 (B L (e i) (f i)) = -B L (e i) (f i) := by
  rw [aux_eq_lem_8101, t.aux_sym_3644, t.sf, map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (t.aux_sym_65 i), aux_sym_144]
theorem aux_sym_106 : B L (B L (e j) (f j)) (f i) = -(A i j : ℂ) • f i := by
  have d := congrArg (S aux_sym_4629) (t.he i j)
  rw [aux_eq_lem_8101, t.aux_sym_76, eq_of_complex_lem_864, t.aux_sym_3644, map_intCast, map_smul, map_neg, LinearMap.neg_apply, smul_comm] at d
  rw [neg_smul, ← smul_right_injective _ (t.aux_sym_65 i) d, neg_neg]
theorem aux_sym_260 : B L (B L (e i) (f i)) (B L (e j) (f j)) = 0 := by rw [aux_sym_7980, t.he, t.aux_sym_106]; simp
theorem aux_sym_9789 (cm : aux_sym_3590 E) : c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (t.aux_sym_1305 i)
  rw [(eq_div_iff a).2 (congrFun (t.aux_sym_3644 i) k).symm]
  exact div_mem (aux_lem_4229 cm (t.aux_sym_5495 i k)) (t.aux_sym_2417 i k)
theorem AuxNs367 (σ : aux_sym_5908) : S σ (f i) = (σ (c i))⁻¹ • S (aux_sym_4629.trans σ) (e i) := by
  rw [← aux_eq_lem_10052, t.aux_sym_3644, eq_of_complex_lem_864, inv_smul_smul₀ ((map_ne_zero σ).2 (t.aux_sym_65 i))]
theorem aux_mem_lem_1005 (a : x ∈ aux_sym_5737 L e f) : S aux_sym_4629 x ∈ aux_sym_5737 L e f := aux_mem_lem_1558 aux_lem_24185 (fun i =>
  ⟨by rw [t.aux_sym_3644]; exact Submodule.smul_mem _ _ (aux_mem_lem_1644 i), by rw [t.sf]; exact Submodule.smul_mem _ _ (aux_mem_lem_1976 i)⟩) a
theorem mem_of_complex_lem_135 (cm : aux_sym_3590 E) (p : aux_sym_360 E σ (.refl ℂ)) (a : x ∈ aux_sym_5737 L e f) : S σ x ∈ aux_sym_5737 L e f := by
  have : ∀ v ∈ aux_sym_5737 L e f, AuxStruct101 E v → S σ v ∈ aux_sym_5737 L e f := fun v a b => (aux_sym_360.aux_sym_105 cm p.symm).elim
    (fun k => by rw [b.congr k]; exact a) fun k => by rw [b.conj k]; exact t.aux_mem_lem_1005 a
  exact aux_mem_lem_1558 aux_lem_24185 (fun i => ⟨this _ (aux_mem_lem_1976 i) (t.aux_sym_5495 i), this _ (aux_mem_lem_1644 i) (t.aux_sym_2417 i)⟩) a
theorem aux_sym_1126 (F : aux_decl_960 L E e f) (p : ¬ aux_sym_360 E σ ρ) (a : x ∈ aux_sym_5737 L e f) (b : y ∈ aux_sym_5737 L e f) : B L (S σ x) (S ρ y) = 0 := by
  have k : ∀ τ : aux_sym_5908, aux_sym_360 E τ (σ.trans ρ.symm) → ∀ i, S τ (e i) ∈ aux_sym_79 L (aux_sym_5737 L e f) ⊥ := fun τ q i =>
    aux_lem_12184 aux_lem_33340 ((F τ).resolve_left (fun s => p fun u v w =>
      ρ.symm_apply_eq.1 ((q u v w).symm.trans (s u v w))) i)
  have := aux_iff_lem_929.1 (aux_mem_lem_1558 (σ := σ.trans ρ.symm) (aux_lem_11301 bot_le) (fun i => ⟨k _ (fun _ _ _ => rfl) i, by
    rw [t.AuxNs367]; exact Submodule.smul_mem _ _ (k _ (fun u _ w => (congrArg (σ.trans ρ.symm) w :)) i)⟩) a) y b
  rw [← aux_eq_lem_4214 ρ (S σ x), ← aux_eq_lem_8101, aux_eq_lem_10052, show B L _ y = 0 from this, map_zero]
theorem mk' (cm : aux_sym_3590 E) (aux_sym_1814 : aux_sym_7490 A ∧ 0 < r) (F : aux_decl_960 L E e f) {J : aux_sym_3583 n ℝ} {μ : aux_sym_5908 → Fin r → ℤ}
    (h : ∀ σ i, B L (aux_sym_135 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ aux_sym_5737 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : AuxNs2409 L J E A ⊤, P.aux_sym_142 ∧ P.μ = μ := by
  have aux_sym_5862 : ∀ x, x ∈ aux_sym_13 (⊤ : aux_sym_5898 n) := fun x => aux_lem_3956.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, aux_sym_1814, fun i => ⟨t.e0 i, fun k => ⟨t.aux_sym_5495 i k, t.aux_sym_2417 i k⟩, t.aux_sym_3644 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.aux_sym_2110 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => aux_sym_5862 _, fun _ _ => aux_sym_5862 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => aux_mem_lem_1558 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.AuxNs367]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W aux_sym_3055 aux_sym_2416 σ i j => (F σ).elim
    (fun p => aux_le_lem_4531 aux_sym_3055 aux_sym_2416 (aux_mem_lem_252 (t.mem_of_complex_lem_135 cm p (aux_mem_lem_1976 i)) (aux_mem_lem_1976 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : aux_sym_360 E σ (.refl ℂ)
  · rcases aux_sym_360.aux_sym_105 cm p.symm with k | k
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).congr k]; exact t.aux_sym_260 i j
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).conj k, show S aux_sym_4629 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.aux_sym_76 i, map_neg, LinearMap.neg_apply, t.aux_sym_260, neg_zero]
  · exact t.aux_sym_1126 F p (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)) (aux_mem_lem_252 (aux_mem_lem_1976 j) (aux_mem_lem_1644 j))
end AuxNs2322
end

variable {J : aux_sym_3583 n ℝ} {U : aux_sym_5898 n} (P : AuxNs2409 L J E A U) {σ ρ : aux_sym_5908}
theorem aux_sym_9805 : AuxNs2322 L E A P.e P.f P.c := ⟨P.aux_sym_1814.1.two, fun i => (P.mem i).1, fun i k => ((P.mem i).2.1 k).1,
  fun i k => ((P.mem i).2.1 k).2, fun i => (P.mem i).2.2, fun i j => (P.rel i j).1.trans (Int.cast_smul_eq_zsmul ℂ _ _).symm,
  fun i j => (P.rel i j).2⟩
theorem aux_sym_4448 (σ : aux_sym_5908) (i : Fin r) : B L (aux_sym_135 J) (S σ (P.e i)) = (I * P.μ σ i) • S σ (P.e i) := P.aux_sym_4448 σ i
theorem aux_lem_13469 (h : ∀ a ∈ E, ρ a = σ a) : P.μ ρ = P.μ σ := funext fun i => aux_eq_lem_5759
  (by rw [← aux_sym_4448, ((aux_sym_9805 P).aux_sym_5495 i).congr h, aux_sym_4448]) (aux_ne_zero_lem_852 (σ := ρ) ((aux_sym_9805 P).e0 i))
theorem aux_eq_lem_13864 (h : ∀ a ∈ E, ρ a = star (σ a)) : P.μ ρ = -P.μ σ := funext fun i => aux_eq_lem_5759
  (by rw [← aux_sym_4448, ((aux_sym_9805 P).aux_sym_5495 i).conj h, aux_eq_lem_13209 (aux_sym_4448 P σ i)]; rfl) (aux_ne_zero_lem_852 (σ := ρ) ((aux_sym_9805 P).e0 i))
theorem aux_sym_7270 (cm : aux_sym_3590 E) (σ : aux_sym_5908) (i : Fin r) : B L (aux_sym_135 J) (S σ (P.f i)) = -(I * P.μ σ i) • S σ (P.f i) := by
  rw [(aux_sym_9805 P).AuxNs367, map_smul, aux_sym_4448, aux_eq_lem_13864 P (σ := σ) fun a m => (cm.2.2 σ a m).2, smul_comm]; simp
theorem gen {W : Submodule ℂ (aux_sym_3583 n ℂ)} (s : Lie.Sub L W) (h : ∀ σ i, S σ (P.e i) ∈ W) : aux_sym_13 U ≤ W := P.gen.2 ⟨s, h⟩
theorem aux_le_lem_3582 : aux_sym_5737 L P.e P.f ≤ aux_sym_13 U := aux_le_lem_4531 P.gen.1.1 fun i => ⟨P.gen.1.2 (.refl ℂ) i,
  show S (.refl ℂ) _ ∈ _ from (aux_sym_9805 P).AuxNs367 i _ ▸ Submodule.smul_mem _ _ (P.gen.1.2 _ i)⟩
theorem aux_sym_407 {x y : aux_sym_3583 n ℂ} (a : x ∈ aux_sym_13 U) (b : y ∈ aux_sym_5737 L P.e P.f) : B L x y ∈ aux_sym_5737 L P.e P.f := by
  have k : ∀ σ i j, B L (S σ (P.e i)) (P.e j) ∈ aux_sym_5737 L P.e P.f := P.aux_sym_407 _ aux_lem_24185 fun i => ⟨aux_mem_lem_1976 i, aux_mem_lem_1644 i⟩
  refine aux_iff_lem_929.1 (gen P (aux_lem_11301 le_rfl) (fun σ i => aux_lem_12184 aux_lem_24185 fun j => ⟨k σ i j, ?_⟩) a) y b
  have := (aux_sym_9805 P).aux_mem_lem_1005 (k (σ.trans aux_sym_4629) i j)
  rwa [aux_eq_lem_8101, ← aux_eq_lem_10052 aux_sym_4629 σ, aux_eq_lem_9623, (aux_sym_9805 P).aux_sym_3644, map_smul, Submodule.smul_mem_iff _ ((aux_sym_9805 P).aux_sym_65 j)] at this

end aux_sym_6671.LT.A
