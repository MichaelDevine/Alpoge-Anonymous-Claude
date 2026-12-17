import Proofs.Matrix.MatrixTraceRingHomEq
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def aux_sym_7848 (K : Type) [Field K] {a b : Type} (X : Matrix a b ℚ) : Matrix a b K := X.map Rat.cast
def aux_sym_4680 (K : Type) [Field K] {a b : Type} (U : Submodule ℚ (Matrix a b ℚ)) : Submodule K (Matrix a b K) :=
  Submodule.span K (aux_sym_7848 K '' (U : Set (Matrix a b ℚ)))
def aux_sym_6921 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : Matrix ι ρ R := Matrix.of fun i j => Y (i, j) ()
theorem eq_of_matrix_lem_264 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : aux_sym_5049 (aux_sym_6921 Y) = Y := rfl
theorem eq_of_matrix_complex_lem_256 {ι ρ : Type} (X Y : Matrix ι ρ ℂ) : aux_sym_5049 (X - Y) = aux_sym_5049 X - aux_sym_5049 Y := rfl
theorem eq_of_matrix_complex_lem_82 {ι ρ : Type} (c : ℂ) (X : Matrix ι ρ ℂ) : aux_sym_5049 (c • X) = c • aux_sym_5049 X := rfl
theorem aux_eq_lem_11842 {K : Type} [Field K] [CharZero K] {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) :
    aux_sym_7848 K (X * Y) = aux_sym_7848 K X * aux_sym_7848 K Y := Matrix.map_mul (f := Rat.castHom K)
theorem aux_lem_8156 {K : Type} [Field K] [CharZero K] {a b : Type} {X Y : Matrix a b ℚ} (h : aux_sym_7848 K X = aux_sym_7848 K Y) : X = Y := by
  ext i j; exact Rat.cast_injective (congrFun (congrFun h i) j)
theorem aux_eq_lem_12082 {a b : Type} (X : Matrix a b ℤ) : aux_sym_7848 ℂ (X.map Int.cast) = aux_sym_7331 X := by ext; simp [aux_sym_7331, aux_sym_7848]
theorem complex_of_matrix_lem_73 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : aux_sym_5701 fun _ => aux_sym_7848 ℂ X := by
  obtain ⟨N, hN, m, h⟩ := complex_lem_117 fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem aux_sym_5701.aux_sym_138 {a b : Type} {X : ℕ → Matrix a b ℂ} (h : aux_sym_5701 X) (K : ℕ) : ∃ Y, X K = aux_sym_7848 ℂ Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h K
  refine ⟨(D : ℚ)⁻¹ • Z.map Int.cast, ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne') (X K), e]; ext; simp [aux_sym_7848, aux_sym_7331]
def aux_sym_35 (π : Matrix (ι × ρ) (ι × ρ) ℚ) : Submodule ℚ (Matrix ι ρ ℚ) where
  carrier := {x | π * aux_sym_5049 x = aux_sym_5049 x}
  zero_mem' := Matrix.mul_zero π
  add_mem' h h' := (Matrix.mul_add π _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c _ h := (Matrix.mul_smul π c _).trans (congrArg (c • ·) h)
def aux_decl_411 {ι ρ R : Type} (π : Matrix (ι × ρ) (ι × ρ) R) (q : ι × ρ) : Matrix ι ρ R := Matrix.of fun i j => π (i, j) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem aux_mem_lem_1021 {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) (q : ι × ρ) : aux_decl_411 π q ∈ aux_sym_35 π := by
  ext p k; exact congrFun (congrFun h p) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem aux_iff_lem_837 {K : Type} [Field K] [CharZero K] {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) {X : Matrix ι ρ K} :
    X ∈ aux_sym_4680 K (aux_sym_35 π) ↔ aux_sym_7848 K π * aux_sym_5049 X = aux_sym_5049 X := by
  refine ⟨fun hX => ?_, fun e => ?_⟩
  · induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact (aux_eq_lem_11842 π (aux_sym_5049 y)).symm.trans (congrArg (aux_sym_7848 K) hy)
    | zero => exact Matrix.mul_zero _
    | add x y _ _ a b => exact (Matrix.mul_add _ _ _).trans (congrArg₂ (· + ·) a b)
    | smul c x _ a => exact (Matrix.mul_smul _ c _).trans (congrArg (c • ·) a)
  · have : X = ∑ q : ι × ρ, X q.1 q.2 • aux_sym_7848 K (aux_decl_411 π q) := by
      ext i j; simpa [Matrix.sum_apply, mul_apply, aux_sym_7848, aux_decl_411, aux_sym_5049, mul_comm] using (congrFun (congrFun e (i, j)) ()).symm
    rw [this]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, aux_mem_lem_1021 h q, rfl⟩)
def aux_sym_4032 (ι ρ : Type) : (ι × ρ → ℚ) ≃ₗ[ℚ] Matrix ι ρ ℚ where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem trace_finrank_eq_of_matrix_lem {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) : (Module.finrank ℚ (aux_sym_35 π) : ℚ) = π.trace := by
  have : LinearMap.IsProj (aux_sym_35 π) ((aux_sym_4032 ι ρ).conj (toLin' π)) :=
    ⟨fun x => show π * (π * aux_sym_5049 x) = π * aux_sym_5049 x by rw [← Matrix.mul_assoc, h], fun x hx => congrArg aux_sym_6921 hx⟩
  rw [← this.trace, LinearMap.trace_conj', trace_toLin'_eq]
theorem matrix_of_submodule_lem_2 (B : Submodule ℚ (Matrix ι ρ ℚ)) {O : Matrix ι ι ℚ} {ε : ℚ} (hO : Oᵀ = ε • O)
    (nd : ∀ x ∈ B, (∀ y ∈ B, (xᵀ * (O * y)).trace = 0) → x = 0) :
    ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, π * π = π ∧ πᵀ * aux_sym_2926 ρ O = aux_sym_2926 ρ O * π ∧ B = aux_sym_35 π := by
  let β : LinearMap.BilinForm ℚ (Matrix ι ρ ℚ) := LinearMap.mk₂ ℚ (fun x y => (xᵀ * (O * y)).trace)
    (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  have aux_sym_8801 : β.IsRefl := fun x y h => by
    change (yᵀ * (O * x)).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hO, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, show (xᵀ * (O * y)).trace = 0 from h, smul_zero]
  have c : IsCompl B (β.orthogonal B) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint aux_sym_8801).2
    (Submodule.disjoint_def.2 fun x a b => nd x a fun y hy => aux_sym_8801 _ _ (b y hy))
  obtain ⟨f, f1, f2⟩ : ∃ f : Matrix ι ρ ℚ →ₗ[ℚ] Matrix ι ρ ℚ, (∀ x ∈ B, f x = x) ∧ ∀ x ∈ β.orthogonal B, f x = 0 :=
    ⟨LinearMap.ofIsCompl c B.subtype 0, fun x h => LinearMap.ofIsCompl_apply_left c ⟨x, h⟩,
      fun x h => LinearMap.ofIsCompl_apply_right c ⟨x, h⟩⟩
  have aux_sym_2616 : ∀ x, f x ∈ B ∧ x - f x ∈ β.orthogonal B := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, f1 a ha, f2 b hb, add_zero, add_sub_cancel_left]; exact ⟨ha, hb⟩
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, ∀ x, π * aux_sym_5049 x = aux_sym_5049 (f x) :=
    ⟨LinearMap.toMatrix' ((aux_sym_4032 ι ρ).symm.conj f), fun x => by
      ext p k; exact congrFun (LinearMap.toMatrix'_mulVec ((aux_sym_4032 ι ρ).symm.conj f) ((aux_sym_4032 ι ρ).symm x)) p⟩
  have ext : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℚ, (∀ x y : Matrix ι ρ ℚ, (aux_sym_5049 x)ᵀ * (X * aux_sym_5049 y) = (aux_sym_5049 x)ᵀ * (Y * aux_sym_5049 y)) →
      X = Y := fun X Y h => by
    ext p q; simpa [mul_apply, aux_sym_5049, aux_decl_411, one_apply] using congrFun (congrFun (h (aux_decl_411 1 p) (aux_decl_411 1 q)) ()) ()
  refine ⟨π, ext _ _ fun x y => by rw [Matrix.mul_assoc, hπ, hπ, f1 _ (aux_sym_2616 y).1], ext _ _ fun x y => ?_,
    Submodule.ext fun x => ⟨fun h => (hπ x).trans (by rw [f1 x h]), fun h => ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ πᵀ, ← transpose_mul, hπ, hπ, aux_eq_lem_1134, aux_eq_lem_1134, aux_eq_lem_5330, aux_eq_lem_5330]
    have a : β _ _ = 0 := (aux_sym_2616 y).2 _ (aux_sym_2616 x).1
    have b : β _ _ = 0 := aux_sym_8801 _ _ ((aux_sym_2616 x).2 _ (aux_sym_2616 y).1)
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    ext; exact a.trans b.symm
  · rw [show x = f x from congrArg aux_sym_6921 (h.symm.trans (hπ x))]; exact (aux_sym_2616 x).1
theorem of_matrix_complex_lem_18 {a : Type} [Fintype a] {X : ℕ → Matrix a Unit ℂ}
    (h : ∀ q, aux_sym_10453 fun K => (Matrix.of fun _ _ => X K q () : Matrix Unit Unit ℂ)) : aux_sym_10453 X := fun N hN => by
  choose K₀ h0 h using fun q => h q N hN
  refine ⟨∏ q, K₀ q, Finset.prod_pos fun q _ => h0 q, fun K a b => ?_⟩
  choose Z e using fun q => h q K a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans b)
  exact ⟨Matrix.of fun q _ => Z q () (), by ext q k; exact congrFun (congrFun (e q) ()) ()⟩
omit [DecidableEq ι] [DecidableEq ρ] in
theorem trace_eq_lem_70 {O : Matrix ι ι ℂ} (hO : Oᵀ = -O) {μ : Matrix ρ ρ ℂ} (hμ : μ.IsSymm) (x y : Matrix ι ρ ℂ) :
    ((yᵀ * O * x - xᵀ * O * y) * μ).trace = -2 * (xᵀ * (O * (y * μ))).trace := by
  rw [Matrix.sub_mul, trace_sub, ← trace_transpose (yᵀ * O * x * μ), transpose_mul, hμ.eq, trace_mul_comm]
  simp [hO, Matrix.mul_assoc]; ring
def aux_sym_2639 (Ω : Matrix ι ι ℤ) (c : ℂ) (a : Matrix ι ι ℂ) (v : Matrix ι ρ ℂ) (S : Matrix ρ ρ ℂ) : aux_sym_7414 ι ρ ℂ :=
  fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * aux_sym_9701 Ω)) 0) (fromBlocks (-c • 1) S 0 (c • 1))
theorem aux_sym_8482 {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ aux_sym_2771 : (ι → ℂ) → ℂ} (D : aux_sym_2482 Ω χ J Θ) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771)
    (F : AuxNs6468 Ω Θ) (F' : AuxNs6468 Ω aux_sym_2771) {v v' : Matrix ι ρ ℝ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → aux_sym_7414 ι ρ ℤ}
    (M : aux_sym_10006 Ω σ Θ aux_sym_2771 (v.map ofReal) (v'.map ofReal) s s' U) (aux_sym_9323 : s.IsSymm) (aux_sym_2848 : s'.IsSymm) (pos : (-(aux_sym_1372 Ω * J)).PosDef)
    {B : Submodule ℚ (Matrix ι ρ ℚ)} {L : Submodule ℚ (Matrix ρ ρ ℚ)} {O : Matrix ι ι ℚ} (hO : O = Ω.map Int.cast)
    (hL : ∀ S ∈ L, S.IsSymm) (hB : ∀ x ∈ B, ∀ y ∈ B, yᵀ * O * x - xᵀ * O * y ∈ L) (aux_sym_5952 : ∀ b ∈ B, J * aux_sym_7848 ℝ b ∈ aux_sym_4680 ℝ B)
    (aux_sym_6589 : v ∈ aux_sym_4680 ℝ B) (hs : s ∈ aux_sym_4680 ℂ L) : ∃ (b₀ : Matrix ι ρ ℚ) (c₀ : Matrix ρ ρ ℚ) (B' : Submodule ℚ (Matrix ι ρ ℚ))
      (𝒯 : Set (Matrix ι ι ℚ)) (b : ℕ → Matrix ι ρ ℚ) (c : ℕ → Matrix ρ ρ ℚ) (d : ℕ → aux_sym_7414 ι ρ ℤ), c₀.IsSymm ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ (∀ X ∈ 𝒯, J' * aux_sym_7848 ℝ X = aux_sym_7848 ℝ X * J') ∧
      (∀ a, (∀ X ∈ 𝒯, a * X = X * a) → ∀ x ∈ B', a * x ∈ B') ∧ (∀ x ∈ B', ∀ y ∈ B', yᵀ * O * x - xᵀ * O * y ∈ L) ∧
      v' + aux_sym_7848 ℝ b₀ ∈ aux_sym_4680 ℝ B' ∧ s' + (aux_sym_7848 ℂ c₀ + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * aux_sym_9701 Ω * aux_sym_7848 ℂ b₀ -
        (aux_sym_7848 ℂ b₀)ᵀ * aux_sym_9701 Ω * v'.map ofReal)) ∈ aux_sym_4680 ℂ L ∧ (∀ K, b K ∈ B' ∧ c K ∈ L) ∧ (aux_sym_5701 fun K => aux_sym_7848 ℂ (b K)) ∧
      (aux_sym_5701 fun K => aux_sym_7848 ℂ (c K)) ∧
      (aux_sym_10453 fun K => aux_sym_8878 Ω 1 (aux_sym_7848 ℂ b₀) (aux_sym_7848 ℂ c₀) * aux_sym_9701 (U K) - aux_sym_8878 Ω 1 (aux_sym_7848 ℂ (b K)) (aux_sym_7848 ℂ (c K)) * aux_sym_9701 (d K)) ∧
      ∀ x ∈ B, ∃ (x' : ℕ → Matrix ι ρ ℚ) (k : ℕ → ℤ), (∀ K, x' K ∈ B') ∧ (aux_sym_5701 fun K => aux_sym_7848 ℂ (x' K)) ∧
        ∀ (t : ℂ) a (a' : ℕ → Matrix ι ι ℂ) S, (aux_sym_10453 fun K => aux_sym_9701 (U K).toBlocks₁₁ * a - a' K * aux_sym_9701 (U K).toBlocks₁₁) →
          aux_sym_10453 fun K => aux_sym_9701 (d K) * aux_sym_2639 Ω t a (aux_sym_7848 ℂ x) S - aux_sym_2639 Ω t (a' K) (aux_sym_7848 ℂ (x' K)) ((k K : ℂ) • S) * aux_sym_9701 (d K) := by
  have aux_sym_2538 : aux_sym_7848 ℂ O = aux_sym_9701 Ω := hO ▸ aux_eq_lem_12082 Ω
  have h_step_21708 : aux_sym_7848 ℝ O = aux_sym_1372 Ω := by rw [hO]; ext; simp [aux_sym_7848, eq_of_matrix_lem_579]
  have aux_sym_2887 : (aux_sym_9701 Ω)ᵀ = -aux_sym_9701 Ω := by rw [← eq_of_matrix_lem_410, D.form.aux_sym_3752, map_neg]
  have aux_sym_3833 : aux_sym_2926 ρ (aux_sym_9701 Ω) * aux_sym_2926 ρ (aux_sym_9701 Ω) = -1 := by rw [aux_lem_9406, ← map_mul, D.form.sq, map_neg, map_one, matrix_eq_lem_98]
  have can : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℂ, aux_sym_2926 ρ (aux_sym_9701 Ω) * X = aux_sym_2926 ρ (aux_sym_9701 Ω) * Y → X = Y := fun X Y h => by
    simpa [← mul_assoc, aux_sym_3833] using congrArg (aux_sym_2926 ρ (aux_sym_9701 Ω) * ·) h
  have aux_sym_8938 : ∀ {π : Matrix (ι × ρ) (ι × ρ) ℚ} {X : Matrix ι ρ ℝ}, aux_sym_7848 ℝ π * aux_sym_5049 X = aux_sym_5049 X ↔
      aux_sym_7848 ℂ π * aux_sym_5049 (X.map ofReal) = aux_sym_5049 (X.map ofReal) := by
    simp [← Matrix.ext_iff, mul_apply, aux_sym_7848, aux_sym_5049, ← ofReal_inj]
  have aux_sym_9137 : ∀ {a : Type} [Fintype a] {π : Matrix (a × ρ) (a × ρ) ℚ} {x : Matrix a ρ ℚ}, x ∈ aux_sym_35 π ↔
      aux_sym_7848 ℂ π * aux_sym_5049 (aux_sym_7848 ℂ x) = aux_sym_5049 (aux_sym_7848 ℂ x) := fun {_ _ π x} =>
    ⟨fun h => (aux_eq_lem_11842 π (aux_sym_5049 x)).symm.trans (congrArg (aux_sym_7848 ℂ) h), fun h => aux_lem_8156 ((aux_eq_lem_11842 π (aux_sym_5049 x)).trans h)⟩
  have aux_sym_5581 : ∀ x y : Matrix ι ρ ℚ, aux_sym_7848 ℂ (yᵀ * O * x - xᵀ * O * y) =
      (aux_sym_7848 ℂ y)ᵀ * aux_sym_9701 Ω * aux_sym_7848 ℂ x - (aux_sym_7848 ℂ x)ᵀ * aux_sym_9701 Ω * aux_sym_7848 ℂ y := fun x y => by rw [← aux_sym_2538]; ext; simp [aux_sym_7848, mul_apply]
  obtain ⟨π, p1, p2, rfl⟩ := matrix_of_submodule_lem_2 B (O := O) (ε := -1) (by rw [hO, ← transpose_map, D.form.aux_sym_3752]; ext; simp)
    fun x hx h => by
      have h1 : ∀ Y ∈ aux_sym_4680 ℝ B, ((aux_sym_7848 ℝ x)ᵀ * (aux_sym_1372 Ω * Y)).trace = 0 := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          simpa [← h_step_21708, trace, mul_apply, aux_sym_7848] using congrArg (Rat.cast : ℚ → ℝ) (h y hy)
        | zero => simp
        | add x y _ _ a b => simp [Matrix.mul_add, a, b]
        | smul c x _ a => simp [a]
      have h2 := (pos.posSemidef.conjTranspose_mul_mul_same (aux_sym_7848 ℝ x)).trace_eq_zero_iff.1 (by
        simpa [Matrix.mul_assoc] using h1 _ (aux_sym_5952 x hx))
      ext i j
      by_contra h0
      refine (pos.dotProduct_mulVec_pos (x := (aux_sym_7848 ℝ x).col j) fun e => h0 (by simpa [aux_sym_7848] using congrFun e i)).ne' ?_
      rw [Matrix.mul_assoc] at h2; exact congrFun (congrFun h2 j) j
  obtain ⟨p, aux_sym_1323, -, rfl⟩ := matrix_of_submodule_lem_2 L (O := 1) (ε := 1) (by simp) fun x hx h =>
    trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h x hx)
  have aux_sym_8407 : ∀ {a : Type} [Fintype a] [DecidableEq a], aux_sym_5701 fun _ : ℕ => (1 : Matrix a a ℂ) := by
    intro a _ _; simpa using aux_sym_8341 fun _ => (1 : Matrix a a ℤ)
  obtain ⟨n, hn, aux_sym_5944⟩ := aux_sym_8407.aux_sym_60 (complex_of_matrix_lem_73 p)
  obtain ⟨Z, aux_sym_5944⟩ := aux_sym_5944 0
  let μ : ρ × ρ → Matrix ρ ρ ℤ := fun q => aux_decl_411 Zᵀ q + (aux_decl_411 Zᵀ q)ᵀ
  have μs : ∀ q, (μ q).IsSymm := fun q => isSymm_add_transpose_self _
  have μ1 : ∀ q (X : Matrix ρ ρ ℂ), (X * aux_sym_7331 (μ q)).trace = n * ((1 - aux_sym_7848 ℂ p) * aux_sym_5049 (X + Xᵀ) : Matrix _ Unit ℂ) q () :=
    fun q X => by
      rw [← smul_eq_mul (n : ℂ), ← Matrix.smul_apply, ← Matrix.smul_mul, show (n : ℂ) • (1 - aux_sym_7848 ℂ p) = aux_sym_7331 Z from aux_sym_5944]
      simp only [μ, aux_decl_411, aux_sym_7331, aux_sym_5049, trace, diag_apply, mul_apply, map_apply, of_apply, Matrix.add_apply, transpose_apply,
        Fintype.sum_prod_type, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, mul_comm (X _ _)]
      rw [add_comm, Finset.sum_comm (f := fun i j => (Z q (i, j) : ℂ) * X j i)]
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have μ2 : ∀ {X : Matrix ρ ρ ℂ}, X.IsSymm → ((∀ q, (X * aux_sym_7331 (μ q)).trace = 0) ↔ aux_sym_7848 ℂ p * aux_sym_5049 X = aux_sym_5049 X) := fun {X} h => by
    simp only [μ1, h.eq, mul_eq_zero_iff_left n0, show aux_sym_5049 (X + X) = aux_sym_5049 X + aux_sym_5049 X from rfl, Matrix.mul_add, Matrix.add_apply,
      add_self_eq_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero]
    exact ⟨fun h => by ext q k; exact (h q).symm, fun h q => by rw [h]⟩
  have aux_sym_6682 : ∀ x y : Matrix ι ρ ℂ, (yᵀ * aux_sym_9701 Ω * x - xᵀ * aux_sym_9701 Ω * y).IsSymm := fun x y => by
    simp [IsSymm, aux_sym_2887, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have aux_sym_2682 : ∀ (x y : Matrix ι ρ ℂ) (ν : Matrix ρ ρ ℂ), (xᵀ * (aux_sym_9701 Ω * (y * ν))).trace =
      ((aux_sym_5049 x)ᵀ * (aux_sym_2926 ρ (aux_sym_9701 Ω) * (aux_sym_10087 ι ν * aux_sym_5049 y)) : Matrix Unit Unit ℂ) () () := fun x y ν => by
    rw [← eq_of_matrix_lem_675, aux_eq_lem_1134, aux_eq_lem_5330]; rfl
  have aux_sym_3199 : (aux_sym_7848 ℂ π)ᵀ * aux_sym_2926 ρ (aux_sym_9701 Ω) = aux_sym_2926 ρ (aux_sym_9701 Ω) * aux_sym_7848 ℂ π := by
    have := congrArg (aux_sym_7848 ℂ) p2
    rwa [aux_eq_lem_11842, aux_eq_lem_11842, show aux_sym_7848 ℂ (aux_sym_2926 ρ O) = aux_sym_2926 ρ (aux_sym_7848 ℂ O) from aux_lem_20922 (Rat.castHom ℂ) O, aux_sym_2538] at this
  obtain ⟨κ, V⟩ := M.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M.aux_decl_389 D' V
  obtain ⟨π', b₀, h_step_50153, aux_sym_1749, r1, r2, aux_sym_1252, e, aux_sym_8663, hb, ε, H⟩ := matrix_trace_eq_zero_lem_5 D D' ⟨⟨_, _, D⟩, ⟨_, _, D'⟩, h₁, v₁, F, F'⟩ l₁
    (fun _ _ => ofReal_im _) (fun _ _ => ofReal_im _) (complex_of_matrix_lem_73 π) (by rw [← aux_eq_lem_11842, p1]) aux_sym_3199 (by
      have a : aux_sym_7848 ℂ π * (aux_sym_2926 ρ (aux_sym_267 J) * aux_sym_7848 ℂ π) = aux_sym_2926 ρ (aux_sym_267 J) * aux_sym_7848 ℂ π := by
        ext x y
        have := aux_sym_8938.1 ((aux_iff_lem_837 p1).1 (aux_sym_5952 _ (aux_mem_lem_1021 p1 y)))
        rw [show (J * aux_sym_7848 ℝ (aux_decl_411 π y)).map ofReal = aux_sym_267 J * aux_decl_411 (aux_sym_7848 ℂ π) y by ext; simp [mul_apply, aux_sym_7848, aux_decl_411, eq_of_matrix_lem_385],
          ← aux_eq_lem_1134] at this
        exact congrFun (congrFun this x) ()
      have b : (aux_sym_2926 ρ (aux_sym_267 J))ᵀ * aux_sym_2926 ρ (aux_sym_9701 Ω) = -(aux_sym_2926 ρ (aux_sym_9701 Ω) * aux_sym_2926 ρ (aux_sym_267 J)) := by
        simpa only [map_add, map_mul, eq_of_matrix_lem_840, aux_eq_lem_13068, eq_of_matrix_lem_543, eq_of_matrix_lem_415, map_zero, add_eq_zero_iff_eq_neg] using
          congrArg aux_sym_267 (D.pow (ρ := ρ)).sp
      have c := congrArg (fun X => Xᵀ * aux_sym_2926 ρ (aux_sym_9701 Ω)) a
      simp only [transpose_mul, mul_assoc, aux_sym_3199, b] at c
      rw [← mul_assoc _ (aux_sym_2926 ρ (aux_sym_9701 Ω)), b, neg_mul, mul_neg, mul_neg, neg_inj, mul_assoc, ← mul_assoc, ← mul_assoc _ (aux_sym_2926 _ _),
        aux_sym_3199, mul_assoc, mul_assoc, a, ← mul_assoc (aux_sym_7848 ℂ π)ᵀ, aux_sym_3199, mul_assoc _ (aux_sym_7848 ℂ π)] at c
      exact (can _ _ c).symm) (aux_sym_8938.1 ((aux_iff_lem_837 p1).1 aux_sym_6589))
  replace H := fun q => H (μ q) (μs q) (can _ _ (by
      rw [← mul_assoc, ← mul_assoc, ← aux_sym_3199, mul_assoc, mul_assoc, mul_zero]
      ext x y
      have := (μ2 (aux_sym_6682 _ _)).2 (aux_sym_5581 _ _ ▸ aux_sym_9137.1 (hB _ (aux_mem_lem_1021 p1 x) _ (aux_mem_lem_1021 p1 y))) q
      rw [trace_eq_lem_70 aux_sym_2887 (μ := aux_sym_7331 (μ q)) ((μs q).map _), mul_eq_zero_iff_left (by norm_num), aux_sym_2682] at this
      exact this)) ((μ2 aux_sym_9323).2 ((aux_iff_lem_837 aux_sym_1323).1 hs) q)
  obtain ⟨π', rfl⟩ := h_step_50153.aux_sym_138 0
  obtain ⟨b₀, hb₀⟩ := aux_sym_1749.aux_sym_191.aux_sym_138 0
  obtain rfl := neg_eq_iff_eq_neg.1 hb₀
  have h_step_2610 : π' * π' = π' := aux_lem_8156 ((aux_eq_lem_11842 _ _).trans r1)
  have h_step_14288 : aux_sym_7848 ℂ p * aux_sym_7848 ℂ p = aux_sym_7848 ℂ p := by rw [← aux_eq_lem_11842, aux_sym_1323]
  choose! k hk using fun K (hK : 0 < K) => eq_of_ring_hom_complex_lem_43 σ hK
  obtain ⟨n₁, e₄, f₁⟩ := M.aux_sym_10448 D.form hk
  have aux_sym_7225 := aux_sym_8341 fun _ => Ω
  have bu := aux_sym_8341 fun K => (U K).toBlocks₁₁
  have aux_sym_768 := of_matrix_lem_231 fun K => aux_sym_6889 (U K)
  have aux_sym_10347 := of_matrix_lem_231 fun K => aux_sym_2387 (U K)
  have aux_sym_3389 := complex_of_matrix_lem_73 b₀
  have h_step_3287 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, aux_sym_5701 X → aux_sym_5701 fun K => aux_sym_5049 (X K) := fun h =>
    h.aux_sym_10448 (fun (p : _ × ρ) (_ : Unit) => p.1) fun p _ => p.2
  have h_step_9434 : ∀ {a : Type} {X : ℕ → Matrix (a × ρ) Unit ℂ}, aux_sym_5701 X → aux_sym_5701 fun K => aux_sym_6921 (X K) := fun h =>
    h.aux_sym_10448 (fun i j => (i, j)) fun _ _ => ()
  have h_step_38618 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, (aux_sym_10453 fun K => aux_sym_5049 (X K)) → aux_sym_10453 X := fun h =>
    h.aux_sym_10448 (fun i j => (i, j)) fun _ _ => ()
  have h_step_20456 := ((aux_sym_10347.add aux_sym_10347.T).add (((aux_sym_768.T.mul aux_sym_7225).mul aux_sym_3389).aux_sym_60 ((aux_sym_3389.T.mul aux_sym_7225).mul aux_sym_768))).aux_decl_448 two_pos
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s' + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * aux_sym_9701 Ω * aux_sym_7848 ℂ b₀ - (aux_sym_7848 ℂ b₀)ᵀ * aux_sym_9701 Ω * v'.map ofReal) :=
    ⟨_, rfl⟩
  have h_step_34857 : aux_sym_10453 fun K => (1 - aux_sym_7848 ℂ p) * aux_sym_5049 s₁ - (1 - aux_sym_7848 ℂ p) * aux_sym_5049 (((2 : ℕ) : ℂ)⁻¹ • (aux_sym_7331 (aux_sym_2387 (U K)) + (aux_sym_7331 (aux_sym_2387 (U K)))ᵀ +
      ((aux_sym_7331 (aux_sym_6889 (U K)))ᵀ * aux_sym_9701 Ω * aux_sym_7848 ℂ b₀ - (aux_sym_7848 ℂ b₀)ᵀ * aux_sym_9701 Ω * aux_sym_7331 (aux_sym_6889 (U K))))) :=
    of_matrix_complex_lem_18 fun q => (((H q).2.aux_decl_448 hn).aux_decl_448 two_pos).congr fun K _ => by
      ext
      simp only [aux_sym_10342, of_apply, Matrix.smul_apply, μ1, smul_eq_mul, inv_mul_cancel_left₀ n0]
      rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.mul_smul, ← Matrix.mul_sub, ← eq_of_matrix_complex_lem_256, ← eq_of_matrix_complex_lem_82]
      refine congrArg (fun X => ((1 - aux_sym_7848 ℂ p) * aux_sym_5049 X : Matrix _ Unit ℂ) q ()) ?_
      simp only [hs₁, transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose, aux_sym_2887, aux_sym_2848.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Nat.cast_ofNat]
      module
  obtain ⟨c₀, hc₀⟩ := (h_step_9434 (of_matrix_complex_lem_73 h_step_34857 ((aux_sym_8407.aux_sym_60 (complex_of_matrix_lem_73 p)).mul (h_step_3287 h_step_20456))).aux_sym_191).aux_sym_138 0
  replace hc₀ : aux_sym_5049 (aux_sym_7848 ℂ c₀) = -((1 - aux_sym_7848 ℂ p) * aux_sym_5049 s₁) := (congrArg aux_sym_5049 hc₀).symm
  have m1 : s₁ + aux_sym_7848 ℂ c₀ ∈ aux_sym_4680 ℂ (aux_sym_35 p) := (aux_iff_lem_837 aux_sym_1323).2 (by
    rw [show aux_sym_5049 (s₁ + aux_sym_7848 ℂ c₀) = aux_sym_5049 s₁ + aux_sym_5049 (aux_sym_7848 ℂ c₀) from rfl, hc₀]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, h_step_14288])
  have aux_sym_6002 := h_step_9434 (h_step_50153.mul (h_step_3287 aux_sym_768))
  have h_step_42661 := h_step_9434 ((complex_of_matrix_lem_73 p).mul (h_step_3287 h_step_20456))
  choose b hb' using aux_sym_6002.aux_sym_138
  choose c hc' using h_step_42661.aux_sym_138
  have ε' : aux_sym_10453 fun K => aux_sym_7331 (aux_sym_6889 (U K)) + aux_sym_7848 ℂ b₀ - aux_sym_7848 ℂ (b K) := h_step_38618 (ε.aux_sym_191.congr fun K _ => by
    rw [← hb']; ext; simp [aux_sym_5049, aux_sym_6921, Matrix.sub_mul]; ring)
  have h_step_49893 := h_step_38618 (X := fun K => ((2 : ℕ) : ℂ)⁻¹ • (aux_sym_7331 (aux_sym_2387 (U K)) + (aux_sym_7331 (aux_sym_2387 (U K)))ᵀ +
      ((aux_sym_7331 (aux_sym_6889 (U K)))ᵀ * aux_sym_9701 Ω * aux_sym_7848 ℂ b₀ - (aux_sym_7848 ℂ b₀)ᵀ * aux_sym_9701 Ω * aux_sym_7331 (aux_sym_6889 (U K)))) + aux_sym_7848 ℂ c₀ - aux_sym_7848 ℂ (c K)) (h_step_34857.aux_sym_191.congr fun K _ => by
    rw [← hc', neg_sub, sub_eq_add_neg _ (_ * aux_sym_5049 s₁), ← hc₀, Matrix.sub_mul, Matrix.one_mul, sub_add_eq_add_sub]; rfl)
  have aux_sym_5355 : ∀ K, aux_sym_9701 (aux_sym_1455 (U K).toBlocks₁₁ (0 : Matrix ι ρ ℤ) 0 (k K) 0) = aux_sym_1455 (aux_sym_9701 (U K).toBlocks₁₁) 0 0 (k K : ℂ) 0 :=
    fun K => by ext (i | i | i) (j | j | j) <;> simp [aux_sym_1455, eq_of_matrix_lem_860, one_apply, -zsmul_eq_mul, smul_one_eq_diagonal, diagonal_apply]
  have s0 : ∀ {a : Type} (X : ℕ → Matrix a a ℂ), aux_sym_10453 fun K => X K - X K := fun X N _ =>
    ⟨1, one_pos, fun K _ _ => ⟨0, by ext; simp [aux_sym_7331]⟩⟩
  simp only [hb', hc'] at aux_sym_6002 h_step_42661
  refine ⟨b₀, c₀, aux_sym_35 π', Set.range fun j : ρ × ρ => Matrix.of fun i i' => π' (i, j.1) (i', j.2), b, c,
    fun K => aux_sym_1455 (U K).toBlocks₁₁ 0 0 (k K) 0, aux_lem_8156 (K := ℂ) ?_, ?_, ?_, fun a h x hx => ?_, fun x hx y hy => ?_,
    (aux_iff_lem_837 h_step_2610).2 (aux_sym_8938.2 ?_), by rwa [hs₁, add_assoc, add_comm (_ • _)] at m1,
    fun K => ⟨aux_sym_9137.2 (by rw [← hb', eq_of_matrix_lem_264, ← Matrix.mul_assoc, r1]), aux_sym_9137.2 (by rw [← hc', eq_of_matrix_lem_264, ← Matrix.mul_assoc, h_step_14288])⟩,
    aux_sym_6002, h_step_42661, (((of_matrix_complex_lem_80 aux_sym_8407 aux_sym_3389 (complex_of_matrix_lem_73 c₀)).aux_lem_33492 n₁).add (of_matrix_complex_lem_118 (k := fun K => k K) (s0 _) (ε'.congr fun K _ => ?_)
      (((ε'.T.mul aux_sym_7225).mul bu).aux_sym_191.congr fun K _ => ?_) ((h_step_49893.add (((f₁.aux_sym_60 ((ε'.T.mul aux_sym_7225).mul (aux_sym_768.add aux_sym_3389))).aux_sym_60
        ((aux_sym_6002.T.mul aux_sym_7225).aux_lem_33492 ε')).aux_decl_448 two_pos)).congr fun K _ => ?_))).congr fun K _ => by
      rw [mul_sub, aux_sym_5355, aux_sym_8878, aux_sym_8878, of_matrix_lem_253, of_matrix_lem_253, one_mul (k K : ℂ), sub_add_sub_cancel], fun x hx => ?_⟩
  · have : ∀ X ∈ aux_sym_4680 ℂ (aux_sym_35 p), X.IsSymm := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact (hL y hy).map _
      | zero => exact isSymm_zero
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.smul c
    have := (this _ m1).sub (hs₁ ▸ aux_sym_2848.add ((aux_sym_6682 _ _).smul _) : s₁.IsSymm)
    rwa [add_sub_cancel_left] at this
  · refine Nat.cast_injective (R := ℚ) ?_
    rw [trace_finrank_eq_of_matrix_lem h_step_2610, trace_finrank_eq_of_matrix_lem p1]
    exact Rat.cast_injective (α := ℂ) (by simpa [trace, aux_sym_7848] using aux_sym_8663)
  · rintro _ ⟨j, rfl⟩
    ext i i'
    simpa [mul_apply, aux_sym_2926, blockDiagonal_apply, Fintype.sum_prod_type, aux_sym_7848, eq_of_matrix_lem_385, ← ofReal_inj] using
      (congrFun (congrFun aux_sym_1252 (i, j.1)) (i', j.2)).symm
  · have : π' * aux_sym_2926 ρ a = aux_sym_2926 ρ a * π' := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simpa [mul_apply, aux_sym_2926, blockDiagonal_apply, Fintype.sum_prod_type] using
        (congrFun (congrFun (h _ ⟨(j, j'), rfl⟩) i) i').symm
    change π' * aux_sym_5049 _ = aux_sym_5049 _
    rw [← aux_eq_lem_1134, ← Matrix.mul_assoc, this, Matrix.mul_assoc, show π' * aux_sym_5049 x = aux_sym_5049 x from hx]
  · rw [aux_sym_9137, aux_sym_5581, ← μ2 (aux_sym_6682 _ _)]
    intro q
    rw [trace_eq_lem_70 aux_sym_2887 (μ := aux_sym_7331 (μ q)) ((μs q).map _), aux_sym_2682, ← aux_sym_9137.1 hx, ← aux_sym_9137.1 hy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_7848 ℂ π')ᵀ, r2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_7848 ℂ π'), ← Matrix.mul_assoc (_ * _) (aux_sym_7848 ℂ π'), (H q).1]
    simp
  · rw [show aux_sym_5049 ((v' + aux_sym_7848 ℝ b₀).map ofReal) = aux_sym_5049 (v'.map ofReal) - aux_sym_5049 (-aux_sym_7848 ℂ b₀) by ext; simp [aux_sym_5049, aux_sym_7848], hb]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, r1]
  · simp
  · simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_one]
    module
  · simp only [transpose_add, transpose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_one, Matrix.mul_zero, Nat.cast_ofNat]
    module
  · have aux_sym_3409 := h_step_9434 (h_step_50153.mul (h_step_3287 (bu.mul (complex_of_matrix_lem_73 x))))
    choose x' hx' using aux_sym_3409.aux_sym_138
    have ex : aux_sym_10453 fun K => aux_sym_9701 (U K).toBlocks₁₁ * aux_sym_7848 ℂ x - aux_sym_7848 ℂ (x' K) := h_step_38618 ((e.mul (h_step_3287 (complex_of_matrix_lem_73 x))).congr fun K _ => by
      rw [← hx', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_9137.1 hx, aux_eq_lem_1134]; rfl)
    refine ⟨x', k, fun K => aux_sym_9137.2 (by rw [← hx', eq_of_matrix_lem_264, ← Matrix.mul_assoc, r1]), by simpa only [hx'] using aux_sym_3409,
      fun t a a' S h => (of_matrix_complex_lem_118 (k := fun _ => 0) (q := fun K => (k K : ℂ) • -((aux_sym_7848 ℂ x)ᵀ * aux_sym_9701 Ω))
        (q' := fun K => -((aux_sym_7848 ℂ (x' K))ᵀ * aux_sym_9701 Ω) * aux_sym_9701 (U K).toBlocks₁₁) h ex ((((complex_of_matrix_lem_73 x).T.aux_lem_33492 e₄).aux_sym_60
          ((ex.T.mul aux_sym_7225).mul bu)).congr fun K _ => ?_) (s0 fun _ => 0)).congr fun K _ => ?_⟩
    · simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    · rw [aux_sym_5355, aux_sym_2639, aux_sym_2639]
      generalize -((aux_sym_7848 ℂ x)ᵀ * aux_sym_9701 Ω) = q
      generalize -((aux_sym_7848 ℂ (x' K))ᵀ * aux_sym_9701 Ω) = q'
      ext (i | i | i) (j | j | j) <;> simp [aux_sym_1455, mul_apply, one_apply, mul_comm]

end aux_sym_9078.AuxNs6879
