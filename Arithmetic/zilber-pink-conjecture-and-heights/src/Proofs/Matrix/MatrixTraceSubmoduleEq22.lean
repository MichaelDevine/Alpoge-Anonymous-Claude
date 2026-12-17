import Proofs.Matrix.MatrixDetFinrankEq22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset aux_sym_6671.L
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair matrixDef_334 aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_3395 AuxNs2478 AuxStruct249 MatrixStruct4 aux_sym_9701 aux_sym_4416 AuxNs4985 AuxNs882)
open aux_sym_10278.A aux_sym_6529 aux_sym_6529.aux_sym_7990
open aux_sym_6529.AuxStruct26 hiding M
variable {D H H' : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a f : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c y₀ : aux_sym_3583 D.n ℝ} {y : aux_sym_3583 H.n ℝ} {l α : aux_sym_5046 D.n ℚ}
theorem aux_eq_lem_8227 (i : Fin D.n) : aux_sym_6863 ρ (Pi.single i 1) = ρ i := by simp [aux_sym_6863]
theorem aux_sym_10728 : aux_sym_4881 (H := D) ρ a 1 = insert a (Set.range ρ) := by simp only [aux_sym_4881, one_mulVec, aux_eq_lem_8227]
theorem complex_eq_lem_352 (x : aux_sym_3583 H.n ℚ) : aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ fun i => (x i : ℂ)) = up ℂ (aux_sym_6863 ρ (φ *ᵥ x)) := (aux_sym_8374 _).trans (by
  rw [show aux_sym_6863 ρ (φ *ᵥ x) = _ from aux_sym_8374 (Z := ℚ) (ρ := ρ) (φ := φ) x]
  simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul, aux_eq_lem_9443])
theorem aux_iff_lem_554 {X : aux_sym_5046 m ℂ} : X ∈ AuxNs4985 ρ a φ ↔ ∀ s ∈ aux_sym_4881 ρ a φ, Commute (up ℂ s) X :=
  ⟨fun h => Set.forall_mem_insert.2 ⟨h.1.symm, Set.forall_mem_range.2 fun _ => complex_eq_lem_352 (ρ := ρ) (φ := φ) _ ▸ (h.2 _).symm⟩,
    fun h => ⟨(h _ (.inl rfl)).symm, alg_hom_sum_mem_of_submodule_lem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X))
      fun i => (h _ (.inr ⟨i, rfl⟩)).symm⟩⟩
theorem aux_sym_3147 (x : aux_sym_3583 H.n ℚ) : aux_sym_6863 ρ (φ *ᵥ x) ∈ Algebra.adjoin ℚ (aux_sym_4881 ρ a φ) :=
  alg_hom_sum_mem_of_submodule_lem (Z := ℚ) (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℚ (aux_sym_4881 ρ a φ)).toSubmodule) (fun j => Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) x
theorem aux_sym_5202 (h : f ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ a φ)) (x : aux_sym_3583 H.n ℚ) : Commute f (aux_sym_6863 ρ (φ *ᵥ x)) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (aux_sym_3147 x) fun s k => (h s k).symm
theorem aux_sym_9753 (p : Pair D m ρ ψ a z t e) (x : aux_sym_3583 D.n ℚ) : aux_sym_6863 ρ x ∈ B a :=
  Commute.sum_right univ (fun k => x k • ρ k) a fun k _ => Commute.smul_right (p.lie k k).2.2 _
theorem aux_sym_10730 (d : AuxStruct249 ρ ψ a y₀ z t e) (k : AuxNs11 ρ ψ z y₀) (u : aux_sym_8165 H D φ c) (hy : aux_sym_4062 φ *ᵥ y + c ∈ D.X)
    (h : ∀ b ∈ AuxNs4985 ρ a φ, b * aux_sym_9701 f = aux_sym_9701 f * b) (U : AuxNs882 ρ ψ a (aux_sym_4062 φ *ᵥ y + c) (φ * φ') f) :
    (∃ Ψ, aux_sym_8003 ψ a f (Algebra.adjoin ℚ (aux_sym_4881 ρ a φ)) (Subalgebra.centralizer ℚ (aux_sym_4881 ρ a (φ * φ'))) ![LinearMap.range (aux_sym_6863 ρ),
      LinearMap.range (aux_sym_6863 ρ ∘ₗ (φ * φ').mulVecLin)] Ψ) ∧ B a = Algebra.adjoin ℚ (insert a (Set.range ρ)) ∧
    (∀ b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ y + c))) ∧
    ∀ x, aux_sym_6863 ρ ((φ * φ') *ᵥ x) * f = 0 → x = 0 := by
  have p := d.pair.1
  have sk := aux_sym_5146 p
  have aux_sym_5336 := aux_lem_12690 p d.cut.aux_sym_10990.2.2.2 k hy
  have le : ∀ {H : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, Algebra.adjoin ℚ (aux_sym_4881 ρ a φ) ≤ B a :=
    @fun _ _ => Algebra.adjoin_le (Set.insert_subset (Commute.refl a) (Set.range_subset_iff.2 fun _ => aux_sym_9753 p _))
  have n1 := aux_lem_3196 p (aux_sym_1800 d.cut.aux_sym_10990.1) (y := y₀) (by simpa [aux_eq_lem_4667] using d.cut.aux_sym_10990.2.2.2) (by simpa [aux_eq_lem_4667] using k)
  have aux_sym_947 : ∀ b, (∀ x ∈ Algebra.adjoin ℚ (aux_sym_4881 (H := D) ρ a 1), Commute x b) → b ∈ Algebra.adjoin ℚ {a} := fun b r => d.aux_sym_947 b
    (r a (Algebra.subset_adjoin (.inl rfl))).symm fun i => (r _ (Algebra.subset_adjoin (aux_sym_10728.ge (.inr ⟨i, rfl⟩)))).symm
  have hS : B a = Algebra.adjoin ℚ (aux_sym_4881 (H := D) ρ a 1) := le_antisymm (fun x r => mem_of_subalgebra_lem_22 n1 fun b s => aux_sym_6257 (Commute.symm r) (aux_sym_947 b s)) le
  have cm : ∀ {H : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ a φ) ↔ aux_sym_9701 b ∈ AuxNs4985 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map aux_injective_lem_345⟩).trans aux_iff_lem_554.symm
  have aux_sym_2417 : ∀ {b}, f * b * f = b → aux_sym_9701 f * aux_sym_9701 b * aux_sym_9701 f = aux_sym_9701 b := fun r => by simpa only [map_mul] using! congrArg (up ℂ) r
  have iso : ∀ b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ y + c)) := fun b r s => by
    refine Commute.of_map (f := Complex.ofRealHom.mapMatrix) (Matrix.map_injective Complex.ofReal_injective) ?_
    have := U.iso _ (cm.1 r)
    rwa [aux_sym_2417 s, show ∀ v, aux_sym_4416 ρ (aux_sym_135 v) = Complex.ofRealHom.mapMatrix (aux_sym_3178 ρ v) from fun v => Matrix.ext fun _ _ => by
      simp [aux_sym_4416, aux_sym_3178, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_135, aux_sym_1372, aux_sym_9701], ← show _ = aux_sym_9701 b from aux_eq_lem_6579 Complex.ofRealHom b] at this
  obtain ⟨Ψ, hΨ⟩ := U.ext
  have aux_sym_5426 := cm.2 U.aux_sym_3817.2.2.1
  refine ⟨⟨Ψ, ⟨sk, aux_eq_lem_13211 p, d.pair.2, fun b r => ⟨aux_sym_947 b (hS ▸ r), aux_sym_4696 p.cm.2.2.2.1 (aux_sym_947 b (hS ▸ r))⟩, hS ▸ n1⟩, ⟨le, fun x r =>
    r a (.inl rfl), fun s r => Commute.symm (le (Algebra.subset_adjoin r)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, aux_lem_3196 p u hy aux_sym_5336, fun b r => ⟨?_,
    (Commute.of_map aux_injective_lem_345 (h _ (cm.1 fun s k => r s (Algebra.subset_adjoin k)))).symm⟩, ⟨U.aux_sym_3817.1, sk.iff.2 U.aux_sym_3817.2.1, aux_sym_5426⟩, fun b r s k =>
    sk.aux_sym_1126 ?_ (r s k), fun b r s aux_sym_3389 => ?_, fun g g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 => ?_⟩, aux_sym_10728 (ρ := ρ) ▸ hS, iso, fun x r => funext fun i =>
    Rat.cast_eq_zero.1 (congrFun (U.aux_sym_3817.2.2.2 (fun i => x i) (by simpa only [complex_eq_lem_352, map_mul, map_zero] using! congrArg (up ℂ) r)) i)⟩
  · rintro _ ⟨x, rfl⟩; exact aux_sym_9753 p _
  · rintro _ ⟨x, rfl⟩; exact aux_sym_9753 p _
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [r _ (Algebra.subset_adjoin (.inl rfl)), r _ (mulVec_mulVec _ φ φ' ▸ aux_sym_3147 (φ' *ᵥ Pi.single i 1) :)]
  · obtain rfl | ⟨i, rfl⟩ := k
    exacts [aux_eq_lem_13211 p, aux_eq_lem_6972 p _]
  · have := aux_sym_6886 p aux_sym_5336 _ (aux_lem_18619 p (Commute.map (r a (.inl rfl)) (up ℝ)).symm (iso b r s)).symm
    rw [aux_eq_lem_3455, ← map_mul, trace_alg_hom_eq_lem] at this
    exact Rat.cast_pos.1 (this.1.lt_of_ne' fun z => aux_sym_3389 (aux_injective_lem_345 ((this.2 z).trans (map_zero _).symm)))
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := hΨ g _ rfl (sk.aux_sym_3790.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (aux_sym_9701 f, aux_sym_9701 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (aux_sym_9701 f, aux_sym_9701 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (aux_sym_8244 _ (mul_mem (mul_mem aux_sym_5426 r) aux_sym_5426) (by simp only [← mul_assoc, U.aux_sym_3817.1, mul_assoc _ f f])).eq)
    (submodule_subalgebra_mem_lem (aux_iff_lem_554.1 r))) aux_sym_10718 aux_sym_1654
  refine ⟨h1, h2, sk.aux_sym_3790.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (aux_sym_9701 1 *ᵥ fun i => x i)
    rw [complex_eq_lem_352, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, aux_eq_lem_8227 i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := aux_sym_10106 fun i => x i
  rw [complex_eq_lem_352] at r
  exact ⟨_, alg_hom_sum_mem_of_submodule_lem (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem aux_eq_lem_16116 (p : Pair D m ρ ψ a z t e) {h : aux_sym_5046 D.n ℝ} {A : aux_sym_5046 m ℝ} (u : Lift ρ ψ a h A) :
    aux_sym_92 ψ A * A = 1 ∧ A * aux_sym_92 ψ A = 1 ∧ ∀ v, A * aux_sym_3178 ρ v * aux_sym_92 ψ A = aux_sym_3178 ρ (h *ᵥ v) :=
  have i := mul_eq_one_comm.1 ((aux_sym_5146 p).aux_sym_3790.1 u.1)
  ⟨(aux_sym_5146 p).aux_sym_3790.1 u.1, i, fun v => (congrArg (· * _) (u.2.2 v)).trans (by rw [mul_assoc, i, mul_one]; rfl)⟩
theorem aux_sym_868 {A A' x y : aux_sym_5046 m ℝ} (i : A' * A = 1) : Commute (A * x * A') (A * y * A') ↔ Commute x y := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc A' A, i, one_mul, (IsUnit.of_mul_eq_one_right _ i).mul_right_inj]
  simp only [← mul_assoc, (IsUnit.of_mul_eq_one _ i).mul_left_inj]
theorem aux_sym_1002 (p : Pair D m ρ ψ a z t e) {i : Fin 2} (b : D.AuxNs199 D α) (h : l * α = α * t i) {A : aux_sym_5046 m ℝ} (u : Lift ρ ψ a (aux_sym_1372 α) A)
    (v : aux_sym_3583 D.n ℝ) : aux_sym_4062 l *ᵥ v = v ↔ Commute (A * up ℝ (e i) * aux_sym_92 ψ A) (aux_sym_3178 ρ v) := by
  obtain ⟨v, rfl⟩ : ∃ w, aux_sym_1372 α *ᵥ w = v := ⟨_, (aux_lem_153 b).symm.aux_sym_73 v⟩
  have k := (p.inv i).2.2.2.2.2.2
  rw [← (aux_eq_lem_16116 p u).2.2, aux_sym_868 (aux_eq_lem_16116 p u).1, aux_sym_192 (show aux_sym_4062 l * aux_sym_1372 α = aux_sym_1372 α * aux_sym_4062 (t i) from (aux_eq_lem_15563 l α).symm.trans (h ▸ aux_eq_lem_15563 _ _))]
  refine (Function.LeftInverse.injective (aux_lem_153 b).aux_sym_73).eq_iff.trans ⟨fun r => (aux_lem_31391 (U := LinearMap.eqLocus (t i).mulVecLin .id)
    (W := (aux_sym_5368 _).toSubmodule.comap (aux_sym_3178 ρ))).2 (fun x s => show Commute _ (aux_sym_3178 ρ (aux_sym_8218 x)) from aux_lem_31049 (ρ := ρ) x ▸
      (Commute.map ((k x).1 s) (up ℝ)).symm) (aux_lem_33201.2 fun g => (eq_of_matrix_linear_map_lem_13 g _ v).symm.trans (congrArg (g ∘ ·) r)), fun r =>
    mem_of_submodule_lem_127 (S := {e i}) (W := LinearMap.eqLocus (aux_sym_4062 (t i)).mulVecLin .id) (by rintro _ rfl; exact r) fun x s =>
      (eq_of_matrix_lem_481 _ x).trans (congrArg aux_sym_8218 ((k x).2 (s _ rfl).symm))⟩
theorem aux_eq_lem_11323 {g g' L : aux_sym_5046 D.n ℝ} (h : aux_sym_10576 D.L g) (i : g * g' = 1) (k : aux_sym_10576 D.L L) (j : L * L = 1)
    (s : ∀ v, L *ᵥ g *ᵥ v = g *ᵥ v ↔ L *ᵥ v = v) : g * L = L * g := by
  have o : ∀ v, L *ᵥ (1 + L) *ᵥ v = (1 + L) *ᵥ v := fun v => by rw [mulVec_mulVec, mul_add, mul_one, j, add_comm]
  have u : L * (g * (1 + L)) = g * (1 + L) := mulVec_injective (funext fun v => by simpa only [mulVec_mulVec] using (s _).2 (o v))
  have w := congrArg transpose (show L * (g' * (1 + L)) = g' * (1 + L) from mulVec_injective (funext fun v => by
    simpa only [mulVec_mulVec] using (s (g' *ᵥ (1 + L) *ᵥ v)).1 (by rw [aux_sym_192 (A' := 1) (B' := 1) (i.trans (one_mul 1).symm), one_mulVec,
      one_mulVec, o])))
  have aux_sym_5336 : Lᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * L := by rw [← congrArg (· * L) (k.aux_sym_9261 j), mul_assoc, j, mul_one]
  have aux_sym_5555 : g'ᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * g := by
    rw [← congrArg (· * g) ((h.aux_decl_130 i).aux_sym_9261 (mul_eq_one_comm.1 i)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  simp only [transpose_mul, transpose_add, transpose_one] at w
  refine aux_eq_lem_12967 two_pos (((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℝ) D.mem).isUnit).mul_left_cancel ?_)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) w * aux_sym_9261 D.L ℝ - aux_sym_9261 D.L ℝ * u - (1 + Lᵀ) * g'ᵀ * aux_sym_5336 - (1 + Lᵀ) * aux_sym_5555 * (L - 1) - aux_sym_5336 * g * (L - 1)
theorem aux_sym_8165.aux_sym_81 (u : aux_sym_8165 H D φ c) {g : aux_sym_5046 D.n ℝ} (h : aux_sym_10576 D.L g) (i : Function.Injective g.mulVec) (k : ∀ v, ∃ w, aux_sym_4062 φ *ᵥ w = g *ᵥ aux_sym_4062 φ *ᵥ v)
    (gc : g *ᵥ c = c) {x x' : aux_sym_3583 H.n ℝ} (p : x ∈ H.X) (p' : x' ∈ H.X) (e : g *ᵥ (aux_sym_4062 φ *ᵥ x + c) = aux_sym_4062 φ *ᵥ x' + c) :
    (g *ᵥ ·) '' ((aux_sym_4062 φ *ᵥ · + c) '' H.X) = (aux_sym_4062 φ *ᵥ · + c) '' H.X := by
  choose w hw using fun j => k (Pi.single j 1)
  have s := aux_sym_192 (show aux_sym_4062 φ * (of w)ᵀ = g * aux_sym_4062 φ from Matrix.ext fun i j => by
    simpa only [mulVec_mulVec, mulVec_single_one] using! congrFun (hw j) i)
  generalize (of w)ᵀ = g' at s
  have m : aux_sym_10576 H.L g' := fun x => mulVec_injective (funext fun v => u.inj (by simp only [← mulVec_mulVec, ← u.hom, s, h.aux_sym_1028]))
  obtain ⟨g'', j⟩ := (mulVec_injective_iff_isUnit.1 fun x y (r : g' *ᵥ x = g' *ᵥ y) => u.inj (i (by rw [← s, ← s, r]))).exists_right_inv
  rw [mulVec_add, gc, ← s] at e
  obtain rfl := u.inj (add_right_cancel e)
  simp only [Set.image_image, mulVec_add, gc, ← s]
  rw [← Set.image_image (aux_sym_4062 φ *ᵥ · + c), Set.Subset.antisymm (b := H.X) (Set.image_subset_iff.2 fun _ => aux_sym_2962.AuxNs4467.aux_decl_445 m j p p') fun v r => ⟨g'' *ᵥ v,
    aux_sym_2962.AuxNs4467.aux_decl_445 (m.aux_decl_130 j) (mul_eq_one_comm.1 j) p' (by rwa [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec]) r, by
      simp only [mulVec_mulVec, j, one_mulVec]⟩]
theorem aux_sym_828 {ι : Type} [Fintype ι] (r : ι → ℕ) {T : ℕ} (h : ∀ i, 0 < r i ∧ r i ≤ T) : ∃ q, 0 < q ∧ q ≤ T ^ Fintype.card ι ∧ ∀ i, r i ∣ q :=
  ⟨∏ i, r i, prod_pos fun i _ => (h i).1, prod_le_pow_card _ _ _ fun i _ => (h i).2, fun i => dvd_prod_of_mem r (mem_univ i)⟩
theorem aux_sym_9322 {i j N : ℕ} {x : Matrix (Fin i) (Fin j) ℚ} (h : matrixDef_334 N x) : ∃ r : ℕ, (0 < r ∧ r ≤ N) ∧ ∀ q, r ∣ q →
    ∃ y : Matrix (Fin i) (Fin j) ℤ, y.map Int.cast = q • x := by
  obtain ⟨r, aux_sym_6612, r1, k⟩ := aux_iff_lem_1642.1 h
  choose y hy using fun i j => Subring.mem_bot.1 (k i j)
  exact ⟨r, ⟨aux_sym_6612, r1⟩, fun _ ⟨s, e⟩ => ⟨s • of y, Matrix.ext fun _ _ => by simp [hy, e, mul_comm r, mul_assoc]⟩⟩
theorem aux_sym_10578 {q : ℕ} (h : ∃ y : aux_sym_5046 m ℤ, y.map Int.cast = q • f) : q • up ℝ f ∈ Λ m :=
  h.imp fun _ k => ((map_nsmul (up ℝ) q f).symm.trans (k ▸ Matrix.ext fun _ _ => Rat.cast_intCast _)).symm
theorem aux_sym_3459 {q : ℕ} (k : ∀ i, q • up ℝ (ρ i) ∈ Λ m) (h : ∃ y : Matrix _ _ ℤ, y.map Int.cast = q • φ) (i : Fin H.n) :
    q ^ 2 • up ℝ (aux_sym_6863 ρ (φ *ᵥ Pi.single i 1)) ∈ Λ m := by
  obtain ⟨y, h⟩ := h
  rw [sq, mul_smul, ← map_nsmul (up ℝ) q, ← map_nsmul (aux_sym_6863 ρ), ← smul_mulVec, ← h]
  simpa only [aux_sym_6863, Fintype.linearCombination_apply, mulVec_single_one, map_sum, smul_sum, col_apply, map_apply, Int.cast_smul_eq_zsmul,
    map_zsmul, smul_comm q] using (Λ m).sum_mem (t := univ) fun j _ => zsmul_mem (k j) (y j i)

variable {J J' E g k u : aux_sym_5046 m ℝ} (h : aux_sym_6650 ψ)
include h
theorem aux_le_lem_2439 (p : AuxNs30 ψ J) (e1 : E * E = E) (e2 : aux_sym_92 ψ E = E) (a : Commute J k) (b : Commute J E) (c : Commute k E) :
    (aux_sym_92 ψ (k * E) * (k * E)).trace ≤ (aux_sym_92 ψ k * k).trace := by
  have := (p _ (a.sub_right (a.mul_right b))).1
  simp only [map_sub, h.mul, e2, mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm E, e1] at this ⊢
  linarith
variable (g1 : aux_sym_92 ψ g * g = 1) (g2 : g * (1 - E) = 1 - E) (e2 : aux_sym_92 ψ E = E)
include g1 g2 e2
theorem aux_sym_3303 : g * E = E * g := by
  have := congrArg (aux_sym_92 ψ) (show aux_sym_92 ψ g * (1 - E) = 1 - E by rw [← g2, ← mul_assoc, g1, one_mul, g2])
  rw [h.mul, h.aux_sym_4684, map_sub, h.aux_sym_62, e2] at this
  linear_combination (norm := noncomm_ring) this - g2
variable (b : Commute J E) (aux_sym_8244 : g * (J * E) = J' * E * g) (aux_sym_5336 : k * E = k) (aux_sym_5555 : E * k = k) (c' : Commute J' k)
include b aux_sym_8244 aux_sym_5336 aux_sym_5555 c'
theorem aux_sym_7980 : Commute J (aux_sym_92 ψ g * k * g) := by
  have i := mul_eq_one_comm.1 g1
  have s := aux_sym_3303 h g1 g2 e2
  refine (IsUnit.of_mul_eq_one _ i).mul_left_cancel ?_
  have e1 : aux_sym_92 ψ g * k = E * aux_sym_92 ψ g * k := by rw [← one_mul E, ← g1, mul_assoc _ g, s, ← mul_assoc, mul_assoc _ g, i, mul_one, mul_assoc, aux_sym_5555]
  linear_combination (norm := noncomm_ring) g * J * e1 * g + aux_sym_8244 * aux_sym_92 ψ g * k * g + J' * E * i * k * g + J' * aux_sym_5555 * g - J' * aux_sym_5336 * g +
    c'.eq * E * g - k * aux_sym_8244 + k * g * b.eq + k * s * J + aux_sym_5336 * g * J - i * k * g * J
theorem aux_sym_9628 (p : AuxNs30 ψ J) (c : Commute J k) {q N : ℕ} (aux_sym_3759 : 0 < N) (aux_sym_4711 : ∀ x ∈ Λ m, q • aux_sym_92 ψ x ∈ Λ m) (eg : g = 1 + (q ^ 13 * N) • u)
    (hu : u ∈ Λ m) (hk : q • k ∈ Λ m) (l : 2 * (aux_sym_92 ψ k * k).trace < q) : Commute k g := by
  have i := mul_eq_one_comm.1 g1
  have h_step_10493 : g ∈ Λ m := eg ▸ add_mem (one_mem _) (nsmul_mem hu _)
  have := aux_sym_4550 h p c (aux_sym_7980 h g1 g2 e2 b aux_sym_8244 aux_sym_5336 aux_sym_5555 c') (N := q ^ 9 * N) (by
    simp only [h.mul, h.aux_sym_4684, mul_assoc, trace_mul_comm (aux_sym_92 ψ g), i, mul_one, ← mul_assoc g, one_mul])
    (?_ : _ = _ • -(q • aux_sym_92 ψ (q • k) * (q • aux_sym_92 ψ u * q • k * g + q • (q • k * u))))
    (neg_mem (mul_mem (aux_sym_4711 _ hk) (add_mem (mul_mem (mul_mem (aux_sym_4711 _ hu) hk) h_step_10493) (nsmul_mem (mul_mem hk hu) q))))
    (l.trans_le (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) q).trans (Nat.le_mul_of_pos_right _ aux_sym_3759))))
  · simpa only [← mul_assoc, i, one_mul] using! (congrArg (g * ·) this).symm
  rw [congrArg (aux_sym_92 ψ) eg, map_add, h.aux_sym_62, add_mul, add_mul, one_mul, congrArg (k * ·) eg]
  simp only [map_nsmul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  module

end aux_sym_6671.aux_sym_532
