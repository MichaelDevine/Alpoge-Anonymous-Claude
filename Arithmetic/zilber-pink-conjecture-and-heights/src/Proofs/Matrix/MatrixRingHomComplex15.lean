import Proofs.Matrix.MatrixRingHomComplex20
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.G
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 (auxDef_12410 L aux_sym_8373 aux_sym_10006 aux_sym_5246 aux_sym_1455 aux_sym_8878 AuxNs2517 aux_sym_7414 aux_sym_7755 aux_decl_24 aux_sym_9701 aux_sym_7331 aux_sym_1357 aux_iff_lem_1224 aux_iff_lem_1830 aux_sym_3970 iff_of_ring_hom_complex_lem_5 aux_sym_10453 aux_sym_5701 aux_sym_6889 aux_sym_2387 aux_lem_30516)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)} {u : ℕ → AuxNs196 (g + r) ℤ}

def aux_decl_38 {a b : Type} (X : Matrix a b ℚ) : Matrix a b ℂ := X.map (Rat.castHom ℂ)
theorem eq_of_matrix_lem_310 {a b : Type} (X : Matrix a b ℚ) : aux_sym_267 (aux_sym_4062 X) = aux_decl_38 X := by ext; simp [aux_sym_267, aux_sym_4062, aux_decl_38]
theorem eq_of_matrix_lem_377 {a b : Type} (X : Matrix a b ℤ) : aux_decl_38 (X.map Int.cast) = aux_sym_7331 X := by ext; simp [aux_sym_7331, aux_decl_38]
theorem aux_eq_lem_12289 {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) : aux_decl_38 (X * Y) = aux_decl_38 X * aux_decl_38 Y := Matrix.map_mul
theorem aux_lem_7235 {a b c : Type} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) : aux_sym_267 (X * Y) = aux_sym_267 X * aux_sym_267 Y :=
  Matrix.map_mul (f := ofRealHom)
theorem aux_eq_lem_5473 {a b : Type} (q : ℚ) (X : Matrix a b ℚ) : aux_decl_38 (q • X) = (q : ℂ) • aux_decl_38 X := by ext; simp [aux_decl_38]
theorem eq_of_matrix_lem_469 {a b : Type} (X Y : Matrix a b ℚ) : aux_decl_38 (X + Y) = aux_decl_38 X + aux_decl_38 Y := by ext; simp [aux_decl_38]
theorem aux_eq_lem_10887 {a b : Type} (X Y : Matrix a b ℚ) : aux_decl_38 (X - Y) = aux_decl_38 X - aux_decl_38 Y := by ext; simp [aux_decl_38]
theorem aux_lem_29068 {a b : Type} {X Y : Matrix a b ℚ} (h : aux_decl_38 X = aux_decl_38 Y) : X = Y := by
  ext i j; exact (Rat.castHom ℂ).injective (congrFun (congrFun h i) j)
theorem aux_lem_7522 {a b : Type} {X Y : Matrix a b ℝ} (h : aux_sym_267 X = aux_sym_267 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem aux_eq_lem_3390 : aux_decl_38 (J (Fin g) ℚ) = aux_sym_9701 (J (Fin g) ℤ) := by rw [← AuxNs6879.aux_sym_9508]; exact eq_of_matrix_lem_377 _
theorem aux_eq_lem_11004 : aux_sym_267 (J (Fin g) ℝ) = aux_sym_9701 (J (Fin g) ℤ) := by rw [← AuxNs6879.aux_eq_lem_14722]; exact AuxNs6879.aux_eq_lem_13068 _
theorem of_matrix_lem_156 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : aux_sym_5701 fun _ => aux_decl_38 X := by
  obtain ⟨N, hN, m, h⟩ := AuxNs6879.complex_lem_117 fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem of_matrix_lem_32 {a b : Type} {X : Matrix a b ℂ} (h : aux_sym_5701 fun _ => X) : ∃ Y, X = aux_decl_38 Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h 0
  exact ⟨(D : ℚ)⁻¹ • Z.map Int.cast, by
    rw [aux_eq_lem_5473, eq_of_matrix_lem_377, ← e, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem aux_eq_lem_7818 (γ : AuxNs196 g ℚ) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) : aux_sym_7098 (aux_decl_38 (aux_sym_175 γ b c)) = aux_sym_8878 (J (Fin g) ℤ) (aux_decl_38 γ) (aux_decl_38 b) (aux_decl_38 c) := by
  have : aux_sym_7098 (aux_sym_175 γ b c) = aux_sym_1455 γ b (-(bᵀ * J (Fin g) ℚ * γ)) 1 (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b)) := by
    rw [aux_sym_175, aux_sym_7739, aux_eq_lem_13265, aux_sym_1455, one_smul]
  refine (congrArg aux_decl_38 this).trans ((AuxNs6879.eq_of_matrix_ring_hom_lem_16 _ _ _ _ _ _).trans ?_)
  rw [aux_sym_8878, map_one, ← aux_eq_lem_3390]
  congr 1 <;> (ext; simp [aux_decl_38, mul_apply])
theorem aux_eq_lem_13894 (aux_sym_1247 : AuxNs459) (aux_sym_9946 : auxDef_13014) (hT : T ∈ aux_sym_10858 g r) {γ : AuxNs196 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : aux_sym_8656 g r ℚ)
    {c : AuxNs4330 r ℚ} (hc : c.IsSymm) : complexDef_601 (aux_sym_175 γ b c) T ∈ aux_sym_10858 g r ∧ aux_sym_358 (complexDef_601 (aux_sym_175 γ b c) T) = complexDef_601 γ (aux_sym_358 T) ∧
      aux_sym_267 (aux_sym_4028 (complexDef_601 (aux_sym_175 γ b c) T)) = aux_decl_38 γ * aux_sym_267 (aux_sym_4028 T) + aux_decl_38 b ∧ aux_sym_9323 (complexDef_601 (aux_sym_175 γ b c) T) = aux_sym_9323 T + (aux_decl_38 c + (2 : ℂ)⁻¹ •
        ((aux_decl_38 γ * aux_sym_267 (aux_sym_4028 T))ᵀ * aux_sym_9701 (J (Fin g) ℤ) * aux_decl_38 b - (aux_decl_38 b)ᵀ * aux_sym_9701 (J (Fin g) ℤ) * (aux_decl_38 γ * aux_sym_267 (aux_sym_4028 T)))) := by
  obtain ⟨a1, a2, -⟩ := (aux_sym_9946 g r).1 T hT
  have e := ((aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ a2).2.2.2.2 γ hγ b c hc
  rw [a1] at e
  have aux_sym_4960 : (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)).IsSymm := (hc.map _).add (IsSymm.smul (by
    generalize toR γ * aux_sym_4028 T = q
    simp [IsSymm, aux_sym_6869, J_transpose, Matrix.mul_assoc, sub_eq_add_neg, add_comm]) _)
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 g r).2.1 _ (AuxNs6879.aux_eq_lem_16387 aux_sym_1247 hγ hT.2).1 (toR γ * aux_sym_4028 T + aux_sym_4062 b) _ (a2.add (aux_sym_4960.map ofReal))
  have x : aux_decl_38 γ * aux_sym_267 (aux_sym_4028 T) = aux_sym_267 (toR γ * aux_sym_4028 T) := by rw [aux_lem_7235, ← eq_of_matrix_lem_310]; rfl
  rw [e, x]
  refine ⟨c1, c2, (congrArg aux_sym_267 aux_sym_10146).trans ?_, aux_sym_10046.trans (congrArg _ ?_)⟩
  · ext; simp [aux_sym_267, aux_sym_4062, aux_decl_38]
  · rw [← aux_eq_lem_11004]
    generalize toR γ * aux_sym_4028 T = q
    ext; simp [aux_sym_267, aux_sym_4062, aux_decl_38, aux_sym_6869, mul_apply]
theorem aux_eq_lem_4413 (aux_sym_9946 : auxDef_13014) (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) (a : aux_sym_358 T = aux_sym_358 T') (b : aux_sym_267 (aux_sym_4028 T) = aux_sym_267 (aux_sym_4028 T'))
    (c : aux_sym_9323 T = aux_sym_9323 T') : T = T' := by
  rw [← ((aux_sym_9946 g r).1 T hT).1, a, aux_lem_7522 b, c, ((aux_sym_9946 g r).1 T' hT').1]
theorem aux_lem_32825 {G : ℕ} {u u' : ℕ → AuxNs196 G ℤ} (c : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N'))
    (c' : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u' N) (u' N')) {α β : AuxNs196 G ℚ}
    (h : aux_sym_10453 fun K => aux_sym_9701 (u' K) * aux_decl_38 α - aux_decl_38 β * aux_sym_9701 (u K)) : aux_sym_5838 u u' α β := by
  obtain ⟨D, A, hD, hA⟩ := AuxNs6879.aux_lem_18546 α
  obtain ⟨E, B, hE, hB⟩ := AuxNs6879.aux_lem_18546 β
  refine ⟨E * D, (E : ℤ) • A, (D : ℤ) • B, by positivity, by rw [AuxNs6879.aux_eq_lem_8133, hA, smul_smul]; norm_cast,
    by rw [AuxNs6879.aux_eq_lem_8133, hB, smul_smul, mul_comm]; norm_cast, fun N hN => ?_⟩
  obtain ⟨K, hK, h⟩ := h N hN
  have p : 0 < K * N := by positivity
  obtain ⟨Z, e⟩ := h (K * N) p (Dvd.intro _ rfl)
  have a : aux_sym_7331 A = (D : ℂ) • aux_decl_38 α := by rw [← eq_of_matrix_lem_377]; exact (congrArg aux_decl_38 hA).trans (aux_eq_lem_5473 _ _)
  have b : aux_sym_7331 B = (E : ℂ) • aux_decl_38 β := by rw [← eq_of_matrix_lem_377]; exact (congrArg aux_decl_38 hB).trans (aux_eq_lem_5473 _ _)
  have := aux_iff_lem_1224.1 (AuxNs6879.of_matrix_complex_lem_113 (A := u' (K * N) * (E : ℤ) • A) (B := (D : ℤ) • B * u (K * N)) (N := N)
    (Z := (E * D : ℤ) • Z) (by
      simp only [AuxNs6879.aux_lem_4235, AuxNs6879.complex_eq_of_matrix_lem_22, a, b, smul_comm (N : ℂ), ← e, mul_smul_comm, smul_mul_assoc]
      change _ • _ • (aux_sym_9701 _ * _) - _ • _ • (_ * aux_sym_9701 _) = _
      push_cast; module))
  rw [map_mul, map_mul, ← aux_iff_lem_1224.1 (c N _ p (Dvd.intro_left _ rfl)), ← aux_iff_lem_1224.1 (c' N _ p (Dvd.intro_left _ rfl)),
    ← map_mul, ← map_mul] at this
  exact aux_iff_lem_1224.2 this
theorem eq_of_complex_lem_740 (A B C D : AuxNs196 (g + r) ℂ) : aux_sym_7098 (A * B - C * D) = aux_sym_7098 A * aux_sym_7098 B - aux_sym_7098 C * aux_sym_7098 D := by
  rw [← aux_eq_lem_14106, ← aux_eq_lem_14106]; rfl
theorem of_matrix_lem_358 {a b : Type} [Fintype a] {N : ℕ} {X Y : Matrix a a ℤ} (h : AuxNs6879.matrixDef_18 N X Y) (D : Matrix a b ℤ) :
    AuxNs6879.matrixDef_18 N (Dᵀ * X * D) (Dᵀ * Y * D) := aux_iff_lem_1830.2 (by simp only [Matrix.map_mul]; rw [aux_iff_lem_1830.1 h])
theorem of_complex_lem_935 {X : ℕ → AuxNs196 (g + r) ℂ} (h : aux_sym_10453 fun K => aux_sym_7098 (X K)) : aux_sym_10453 X :=
  (h.aux_sym_10448 (fun i _ => (aux_sym_7858 g r).symm i) fun _ j => (aux_sym_7858 g r).symm j).congr fun K _ => by ext; simp [aux_sym_7098]
theorem complex_eq_lem_529 {α : AuxNs196 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {D : ℕ} (hD : 0 < D) {A : AuxNs196 g ℤ}
    (hA : aux_sym_345 A = (D : ℚ) • α) : Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ ∧ aux_decl_38 α = (D : ℂ)⁻¹ • aux_sym_9701 A :=
  ⟨AuxNs6879.aux_sym_5009 (by
    rw [AuxNs6879.aux_sym_2869, AuxNs6879.aux_sym_2869, AuxNs6879.aux_eq_lem_7955, AuxNs6879.aux_eq_lem_8133, AuxNs6879.aux_sym_9508, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast), by
    rw [show aux_sym_9701 A = (D : ℂ) • aux_decl_38 α from (eq_of_matrix_lem_377 A).symm.trans ((congrArg aux_decl_38 hA).trans (aux_eq_lem_5473 _ _)),
      inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem aux_lem_6043 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (hF : auxDef_11671) (aux_sym_8407 : aux_sym_10729) : auxDef_7251 := by
  intro g r σ T T' T'' u u'' α hα m m''
  obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((aux_sym_1112 g r).1 ℚ).1 α).1 hα
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_eq_lem_13894 aux_sym_1247 aux_sym_9946 m.src hγ b hc
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, aux_sym_3262⟩, e⟩ := AuxNs6879.aux_sym_6428 l1 aux_sym_1247 g σ _ _ _ _ _ γ hγ m.pure (a2 ▸ m''.pure)
  obtain ⟨b', hb'⟩ : ∃ b', aux_sym_267 (aux_sym_4028 T'') = aux_decl_38 β * aux_sym_267 (aux_sym_4028 T') + b' := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c', hc'⟩ : ∃ c', aux_sym_9323 T'' = aux_sym_9323 T' + (c' + (2 : ℂ)⁻¹ • ((aux_decl_38 β * aux_sym_267 (aux_sym_4028 T'))ᵀ * aux_sym_9701 (J (Fin g) ℤ) * b' -
    b'ᵀ * aux_sym_9701 (J (Fin g) ℤ) * (aux_decl_38 β * aux_sym_267 (aux_sym_4028 T')))) := ⟨aux_sym_9323 T'' - aux_sym_9323 T' - _, by rw [sub_add_cancel, add_sub_cancel]⟩
  have sc : c'.IsSymm := by
    have hO : (aux_sym_9701 (J (Fin g) ℤ))ᵀ = -aux_sym_9701 (J (Fin g) ℤ) := by rw [← AuxNs6879.eq_of_matrix_lem_410, J_transpose, map_neg]
    rw [← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc'
    rw [← hc']
    refine (((aux_sym_9946 g r).1 _ m''.tgt).2.1.sub (IsSymm.smul ?_ _)).sub ((aux_sym_9946 g r).1 _ m.tgt).2.1
    generalize aux_decl_38 β * aux_sym_267 (aux_sym_4028 T') = q
    simp [IsSymm, hO, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  obtain ⟨p1, p2, aux_sym_838⟩ := AuxNs6879.of_matrix_complex_lem_17 (aux_sym_3970 l1 m.pure.src) (aux_sym_3970 l1 m''.pure.src) (aux_sym_3970 l1 m.pure.tgt) (aux_sym_3970 l1 m''.pure.tgt)
    (aux_decl_476 hF m''.pure.src) (aux_decl_476 hF m''.pure.tgt) (aux_sym_4537 aux_sym_8407 m) (aux_sym_4537 aux_sym_8407 m'') hD (complex_eq_lem_529 hγ hD hA).1
    (by rw [a2, ← AuxNs6879.aux_eq_lem_8692, hA, AuxNs6879.aux_eq_lem_5416, smul_mul_assoc, mul_smul_comm, (AuxNs6879.aux_eq_lem_16387 aux_sym_1247 hγ m.pure.src).2])
    (complex_eq_lem_529 hβ hD hB).1 (by simp only [← aux_eq_lem_10275]; exact aux_sym_3262) (complex_eq_lem_529 hγ hD hA).2 (complex_eq_lem_529 hβ hD hB).2 (of_matrix_lem_192 _) (of_matrix_lem_192 _)
    (of_matrix_lem_192 _) (of_matrix_lem_156 b) (of_matrix_lem_156 c) (hc.map _) sc a3 aux_sym_6438 hb' hc'
  obtain ⟨b', rfl⟩ := of_matrix_lem_32 p1
  obtain ⟨c', rfl⟩ := of_matrix_lem_32 p2
  have sc' : c'.IsSymm := aux_lem_29068 sc
  obtain ⟨d1, d2, d3, aux_sym_5663⟩ := aux_eq_lem_13894 aux_sym_1247 aux_sym_9946 m.tgt hβ b' sc'
  exact ⟨_, (((aux_sym_1112 g r).1 ℚ).1 _).2 ⟨β, hβ, b', c', sc', rfl⟩, aux_lem_32825 m.aux_sym_6375 m''.aux_sym_6375 (of_complex_lem_935 (aux_sym_838.congr fun K _ =>
      (eq_of_complex_lem_740 _ _ _ _).trans (by rw [aux_eq_lem_7818, aux_eq_lem_7818]; rfl))),
    aux_eq_lem_4413 aux_sym_9946 m''.tgt d1 (e.trans d2.symm) (hb'.trans d3.symm) (hc'.trans aux_sym_5663.symm)⟩
theorem ring_hom_complex_lem_3 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_8407 : aux_sym_10729) (γ : aux_sym_5458 (g + r)) (hγ : AuxNs3229 γ) (h4 : AuxNs1940 4 (aux_sym_8626 γ.1) 1)
    (hT : T ∈ aux_sym_10858 g r) : RingHomComplexStruct2 (RingEquiv.refl ℂ) T (aux_sym_47 γ.1 T) fun _ => γ.1 := by
  obtain ⟨aux_sym_9366, γ₀, -, -, e0, -⟩ := (aux_sym_1112 g r).2.2.1 γ hγ
  obtain ⟨δ, hδ, b, c, hc, e⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 aux_sym_9366
  obtain rfl : aux_sym_345 γ₀.1 = δ := by rw [← (((aux_sym_1112 g r).1 ℚ).2.2 δ hδ b c).1, ← e, e0]; rfl
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_eq_lem_13894 aux_sym_1247 aux_sym_9946 hT hδ b hc
  rw [← e, ← (aux_sym_1247 _).1] at a1 a2 a3 aux_sym_6438
  obtain ⟨κ, hκ, h⟩ := AuxNs6879.aux_lem_12720 l1 aux_sym_1247 γ₀ (τ := aux_sym_358 T) hT.2 (AuxNs6879.aux_eq_lem_1797 l1 (N := 2) (Or.inl (e0 ▸ h4)))
  have q0 : aux_decl_38 (aux_sym_345 γ₀.1) = aux_sym_9701 γ₀.1 := eq_of_matrix_lem_377 _
  have e1 : aux_sym_9701 (aux_sym_7098 γ.1) = aux_sym_8878 (J (Fin g) ℤ) (aux_sym_9701 γ₀.1) (aux_decl_38 b) (aux_decl_38 c) := by
    rw [← q0, ← aux_eq_lem_7818, ← e]; exact congrArg aux_sym_7098 (eq_of_matrix_lem_377 γ.1).symm
  refine aux_lem_22707 l1 aux_sym_8407 hT a1 ⟨AuxNs6879.ring_hom_complex_of_matrix_lem ?_ ⟨κ, hκ, fun y => ?_⟩, fun _ j => funext fun a => ?_⟩
  · have := congrArg aux_sym_7098 (SymplecticGroup.mem_iff'.1 γ.2)
    rwa [aux_eq_lem_14106, aux_eq_lem_14106, aux_eq_lem_3062] at this
  · rw [a2, a3, aux_sym_6438, e1, q0, aux_sym_8878, AuxNs6879.complex_eq_of_matrix_lem_88 aux_lem_30516 (by
      rw [← AuxNs6879.eq_of_matrix_lem_410, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 γ₀.2]), ← (aux_sym_1247 _).1, aux_sym_8373, aux_sym_8373, AuxNs6879.eq_of_matrix_complex_lem,
      AuxNs6879.eq_of_matrix_complex_lem, h]
    ring
  · refine Int.cast_injective (α := ℂ) ((congrFun (congrFun e1 _) a).trans ((congrFun (AuxNs6879.of_matrix_lem_104 _ _ _ _ _ j) a).trans ?_))
    simp [Pi.single_apply]
theorem eq_of_matrix_lem_202 (l1 : AuxNs382) (aux_sym_9946 : auxDef_13014) (aux_sym_8407 : aux_sym_10729) (m : RingHomComplexStruct2 σ T T' u) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℤ) :
    ∃ u', RingHomComplexStruct2 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, aux_sym_8626 (u' N) = aux_sym_8626 (u N) ∧ (u' N).submatrix (aux_sym_7858 g r' ∘ .inl) (aux_sym_7858 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (aux_sym_7858 g r ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr) * D := by
  have X := aux_sym_4537 aux_sym_8407 m
  obtain ⟨κ, V⟩ := X.am.val
  obtain ⟨-, h, l⟩ := X.aux_decl_389 (aux_sym_3970 l1 m.pure.tgt) V
  have p : ∀ T ∈ aux_sym_10858 g r, _ := fun T hT => (aux_sym_9946 g r').2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T * aux_sym_4062 (D.map Int.cast))
    ((aux_sym_267 (aux_sym_4062 (D.map Int.cast)))ᵀ * aux_sym_9323 T * aux_sym_267 (aux_sym_4062 (D.map Int.cast))) (by
      simp [IsSymm, ((aux_sym_9946 g r).1 T hT).2.1.eq, Matrix.mul_assoc])
  obtain ⟨a1, a2, a3, aux_sym_6438, -⟩ := p T m.src
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := p T' m.tgt
  obtain ⟨k, M⟩ := AuxNs6879.exists_of_matrix_lem_6 h (aux_sym_3970 l1 m.pure.tgt) V.1 (fun N N' a b => by
      have x : AuxNs6879.matrixDef_18 N (aux_sym_6889 (aux_sym_7098 (u N))) (aux_sym_6889 (aux_sym_7098 (u N'))) := fun i j => X.am.aux_sym_6375 N N' a b _ _
      have y : AuxNs6879.matrixDef_18 N (aux_sym_2387 (aux_sym_7098 (u N))) (aux_sym_2387 (aux_sym_7098 (u N'))) := fun i j => X.am.aux_sym_6375 N N' a b _ _
      simp only [aux_iff_lem_1830, Matrix.map_mul, aux_iff_lem_1830.1 x, aux_iff_lem_1830.1 y, and_self])
    (fun N hN => by
      obtain ⟨-, -, -, -, x⟩ := X.aux_sym_1319 aux_lem_30516 hN
      have := of_matrix_lem_358 x D
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc] using this) (l.pull D)
  refine ⟨_, aux_lem_9935 l1 aux_sym_8407 a1 c1 (by rw [auxDef_63, a2, a3, aux_sym_6438, c2, aux_sym_10146, aux_sym_10046, aux_lem_7235, aux_lem_7235, eq_of_matrix_lem_310, eq_of_matrix_lem_377]; exact M),
    fun N => ⟨by rw [aux_eq_lem_10275, aux_eq_lem_10275, aux_eq_lem_13265]; rfl, ?_⟩⟩
  exact (congrArg aux_sym_6889 (aux_eq_lem_13265 _)).trans rfl

end aux_sym_2832.G
