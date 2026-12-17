import Proofs.MvPolynomial.MvpolyMatrixDet114
import Proofs.Matrix.MatrixTraceLinearMapEqZero
import Proofs.MvPolynomial.MvpolyMatrixRingHom6
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.G
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 (auxDef_12410 L aux_sym_8373 aux_sym_10006 aux_sym_5246 aux_sym_1455 aux_sym_8878 AuxNs2517 aux_sym_7414 aux_sym_7755 aux_decl_24 aux_sym_9701 aux_sym_7331 aux_sym_1357 aux_iff_lem_1224 aux_iff_lem_1830 aux_sym_3970 iff_of_ring_hom_complex_lem_5 aux_sym_10453 aux_sym_5701 aux_sym_6889 aux_sym_2387 aux_lem_30516)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)} {u : ℕ → AuxNs196 (g + r) ℤ}

def aux_sym_7098 {R : Type} (A : AuxNs196 (g + r) R) : aux_sym_7414 (aux_sym_6975 g) (Fin r) R := A.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r)
theorem aux_eq_lem_13265 {R : Type} (A : aux_sym_7414 (aux_sym_6975 g) (Fin r) R) : aux_sym_7098 (reindex (aux_sym_7858 g r) (aux_sym_7858 g r) A) = A := by ext; simp [aux_sym_7098]
theorem aux_eq_lem_14106 {R : Type} [CommRing R] (A B : AuxNs196 (g + r) R) : aux_sym_7098 (A * B) = aux_sym_7098 A * aux_sym_7098 B :=
  (submatrix_mul_equiv _ _ _ _ _).symm
theorem aux_eq_lem_10275 {R : Type} (A : AuxNs196 (g + r) R) : aux_sym_8626 A = (aux_sym_7098 A).toBlocks₁₁ := by ext (i | i) (j | j) <;> rfl
theorem aux_sym_2945 (i : Fin g) : aux_sym_7858 g r (.inl (.inl i)) = .inl (Fin.castAdd r i) := rfl
theorem aux_sym_769 (i : Fin g) : aux_sym_7858 g r (.inl (.inr i)) = .inr (Fin.castAdd r i) := rfl
theorem aux_eq_lem_2709 (i : Fin r) : aux_sym_7858 g r (.inr (.inl i)) = .inl (Fin.natAdd g i) := rfl
theorem aux_eq_lem_11182 (i : Fin r) : aux_sym_7858 g r (.inr (.inr i)) = .inr (Fin.natAdd g i) := rfl
theorem aux_eq_lem_3062 : aux_sym_7098 (J (Fin (g + r)) ℤ) = AuxNs2517 (Fin r) (J (Fin g) ℤ) := by
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [aux_sym_7098, J, AuxNs2517, aux_sym_2945, aux_sym_769, aux_eq_lem_2709, aux_eq_lem_11182, one_apply, Fin.ext_iff] <;> omega
theorem aux_iff_lem_1754 {N : ℕ} {A B : AuxNs196 (g + r) ℤ} : AuxNs6879.aux_sym_2711 N (aux_sym_7098 A) (aux_sym_7098 B) ↔ AuxNs1940 N A B :=
  ⟨fun h i j => by simpa [aux_sym_7098] using h ((aux_sym_7858 g r).symm i) ((aux_sym_7858 g r).symm j), fun h _ _ => h _ _⟩
theorem aux_iff_lem_1761 {A : AuxNs196 (g + r) ℤ} :
    AuxNs6879.AuxNs2019 (aux_sym_7098 A) ↔ ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 := by
  refine forall_congr' fun j => ⟨fun h => funext fun a => ?_, fun h => funext fun a => (congrFun h (aux_sym_7858 g r a)).trans ?_⟩
  · obtain ⟨a, rfl⟩ := (aux_sym_7858 g r).surjective a
    exact (congrFun h a).trans (by simp [← aux_eq_lem_11182, Pi.single_apply])
  · simp [← aux_eq_lem_11182, Pi.single_apply]
theorem aux_eq_lem_7025 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : auxDef_4665 τ y = auxDef_12410 τ (aux_decl_24 y) := by
  unfold auxDef_4665 auxDef_12410 AuxNs6879.term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, AuxNs6879.aux_eq_lem_4516, sub_eq_add_neg, neg_div, aux_decl_24]
theorem aux_eq_lem_4476 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : aux_sym_117 τ x y = L (J (Fin g) ℤ) (aux_decl_24 x) (auxDef_12410 τ) (aux_decl_24 y) := by
  rw [aux_sym_117, AuxNs6879.eq_of_matrix_complex_lem, aux_eq_lem_7025, AuxNs6879.aux_sym_165, ← AuxNs6879.aux_eq_lem_13068, AuxNs6879.eq_of_matrix_lem_619, AuxNs6879.aux_eq_lem_14722]
  congr 2
  · simp [dotProduct, aux_decl_24]
  · ext; simp [aux_decl_24, add_comm]
abbrev auxDef_5618 (T : aux_sym_3628 (g + r)) := aux_sym_8373 (J (Fin g) ℤ) (auxDef_12410 (aux_sym_358 T)) (aux_sym_267 (aux_sym_4028 T)) (aux_sym_9323 T)
abbrev auxDef_63 (σ : ℂ ≃+* ℂ) (T T' : aux_sym_3628 (g + r)) (U : ℕ → aux_sym_7414 (aux_sym_6975 g) (Fin r) ℤ) : Prop :=
  aux_sym_10006 (J (Fin g) ℤ) σ (auxDef_12410 (aux_sym_358 T)) (auxDef_12410 (aux_sym_358 T')) (aux_sym_267 (aux_sym_4028 T)) (aux_sym_267 (aux_sym_4028 T')) (aux_sym_9323 T) (aux_sym_9323 T') U
theorem complex_eq_lem_115 (aux_sym_8407 : aux_sym_10729) (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℚ) : aux_sym_376 T y = auxDef_5618 T fun a => (y (aux_sym_7858 g r a) : ℂ) := by
  obtain ⟨x, t, m, rfl⟩ : ∃ (x : aux_sym_6975 g → ℚ) (t m : Fin r → ℚ), y = Sum.elim x (Sum.elim t (-m)) ∘ (aux_sym_7858 g r).symm :=
    ⟨fun i => y (aux_sym_7858 g r (.inl i)), fun i => y (aux_sym_7858 g r (.inr (.inl i))), fun i => -y (aux_sym_7858 g r (.inr (.inr i))), by
      ext a; obtain ⟨a | a | a, rfl⟩ := (aux_sym_7858 g r).surjective a <;> simp⟩
  have e : (fun a => (((Sum.elim x (Sum.elim t (-m)) ∘ (aux_sym_7858 g r).symm) (aux_sym_7858 g r a) : ℚ) : ℂ)) =
      AuxNs6879.aux_decl_101 (aux_decl_24 fun i => x i) (fun i => t i) (-fun i => (m i : ℂ)) := by ext (a | a | a) <;> simp [aux_decl_24]
  rw [((aux_sym_8407 g r).1 T hT).1, e, auxDef_5618, AuxNs6879.eq_of_complex_lem_189, aux_eq_lem_4476, show aux_decl_24 (aux_sym_4028 T *ᵥ fun j => (m j : ℝ)) = aux_sym_267 (aux_sym_4028 T) *ᵥ fun i => (m i : ℂ) by
    ext; simp [aux_decl_24, aux_sym_267, mulVec, dotProduct]]
theorem complex_eq_lem_433 (aux_sym_8407 : aux_sym_10729) (hT : T ∈ aux_sym_10858 g r) (y : aux_sym_6975 (g + r) → ℤ) (N : ℕ) :
    (aux_sym_376 T fun i => (y i : ℚ) / N) = auxDef_5618 T ((N : ℂ)⁻¹ • aux_sym_7755 (y ∘ aux_sym_7858 g r)) := by
  rw [complex_eq_lem_115 aux_sym_8407 hT]; congr 1; ext a; simp [AuxNs6879.aux_eq_lem_4516, div_eq_inv_mul]
theorem aux_eq_lem_10125 (A : AuxNs196 (g + r) ℤ) (y : aux_sym_6975 (g + r) → ℤ) : (A *ᵥ y) ∘ aux_sym_7858 g r = aux_sym_7098 A *ᵥ (y ∘ aux_sym_7858 g r) := by
  rw [aux_sym_7098, submatrix_mulVec_equiv]; congr 2; ext; simp
theorem aux_iff_lem_1769 (aux_sym_8407 : aux_sym_10729) (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) {κ : ℂ} {N N' : ℕ} (a : 0 < N') (b : 2 * N ^ 2 ∣ N')
    {A : AuxNs196 (g + r) ℤ} : (∀ y : aux_sym_6975 (g + r) → ℤ, σ (aux_sym_376 T fun i => (y i : ℚ) / N) = κ * aux_sym_376 T' fun i => ((A *ᵥ y) i : ℚ) / N) ↔
      ∀ y, (N : ℂ) • y ∈ aux_sym_1357 _ → σ (auxDef_5618 T y) = κ * auxDef_5618 T' (aux_sym_9701 (aux_sym_7098 A) *ᵥ y) := by
  have h0 : (N : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at b; omega
  simp only [complex_eq_lem_433 aux_sym_8407 hT, complex_eq_lem_433 aux_sym_8407 hT', aux_eq_lem_10125, ← AuxNs6879.eq_of_matrix_lem_315, ← mulVec_smul]
  refine ⟨fun h y ⟨m, hm⟩ => ?_, fun h y => h _ (by rw [smul_inv_smul₀ h0]; exact AuxNs6879.aux_mem_lem_2402 _)⟩
  have := h (m ∘ (aux_sym_7858 g r).symm)
  rwa [show (m ∘ (aux_sym_7858 g r).symm) ∘ aux_sym_7858 g r = m by ext; simp, hm, inv_smul_smul₀ h0] at this
theorem aux_iff_lem_42 {N : ℕ} {A : AuxNs196 (g + r) ℤ} {k : ℤ} : AuxNs1940 N (Aᵀ * J (Fin (g + r)) ℤ * A) (k • J (Fin (g + r)) ℤ) ↔
    AuxNs6879.aux_sym_2711 N ((aux_sym_7098 A)ᵀ * AuxNs2517 (Fin r) (J (Fin g) ℤ) * aux_sym_7098 A) (k • AuxNs2517 (Fin r) (J (Fin g) ℤ)) := by
  rw [← aux_iff_lem_1754, aux_eq_lem_14106, aux_eq_lem_14106, ← aux_eq_lem_3062]; rfl
theorem aux_lem_23477 (aux_sym_8407 : aux_sym_10729) (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) (aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N'))
    (row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
      AuxNs1940 N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ))
    (val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : aux_sym_6975 (g + r) → ℤ,
      σ (aux_sym_376 T fun i => (y i : ℚ) / N) = κ * aux_sym_376 T' fun i => ((u N' *ᵥ y) i : ℚ) / N) : auxDef_63 σ T T' fun N => aux_sym_7098 (u N) :=
  ⟨⟨fun N N' a b => aux_iff_lem_1754.2 (aux_sym_6375 N N' a b), fun N h => (mul N h).imp fun _ a => ⟨a.1, aux_iff_lem_42.1 a.2⟩,
    val.imp fun _ h => ⟨h.1, fun N N' a b => (aux_iff_lem_1769 aux_sym_8407 hT hT' a b).1 (h.2 N N' a b)⟩⟩, fun N => aux_iff_lem_1761.2 (row N)⟩
theorem aux_sym_4537 (aux_sym_8407 : aux_sym_10729) (m : RingHomComplexStruct2 σ T T' u) : auxDef_63 σ T T' fun N => aux_sym_7098 (u N) := aux_lem_23477 aux_sym_8407 m.src m.tgt m.aux_sym_6375 m.row m.mul m.val
theorem aux_lem_22707 (l1 : AuxNs382) (aux_sym_8407 : aux_sym_10729) (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) (m : auxDef_63 σ T T' fun N => aux_sym_7098 (u N)) :
    RingHomComplexStruct2 σ T T' u := by
  obtain ⟨κ, V⟩ := m.am.val
  refine ⟨hT, hT', iff_of_ring_hom_complex_lem_5.2 ⟨hT.2, hT'.2, ?_⟩, fun N N' a b => aux_iff_lem_1754.1 (m.am.aux_sym_6375 N N' a b), fun N => aux_iff_lem_1761.1 (m.row N),
    fun N h => (m.am.mul N h).imp fun _ a => ⟨a.1, aux_iff_lem_42.2 a.2⟩, κ, V.1,
    fun N N' a b => (aux_iff_lem_1769 aux_sym_8407 hT hT' a b).2 (V.2 N N' a b)⟩
  simp only [aux_eq_lem_10275]; exact (m.aux_decl_389 (aux_sym_3970 l1 hT'.2) V).2.1
theorem aux_lem_9935 (l1 : AuxNs382) (aux_sym_8407 : aux_sym_10729) (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) {U : ℕ → aux_sym_7414 (aux_sym_6975 g) (Fin r) ℤ}
    (m : auxDef_63 σ T T' U) : RingHomComplexStruct2 σ T T' fun N => reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (U N) :=
  aux_lem_22707 l1 aux_sym_8407 hT hT' (by simpa only [aux_eq_lem_13265] using m)
theorem aux_lem_30961 (M : ℕ) (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : aux_sym_347 M τ y = AuxNs6879.matrixComplexDef_102 (J (Fin g) ℤ) (auxDef_12410 τ) M (aux_decl_24 y) := by
  ext c
  rw [aux_sym_347, aux_eq_lem_4476, AuxNs6879.matrixComplexDef_102, show (aux_decl_24 fun i => ((c i : ℕ) : ℝ) / M) = AuxNs6879.aux_sym_5807 M c by
    ext; simp [aux_decl_24, AuxNs6879.aux_sym_5807, AuxNs6879.aux_eq_lem_4516, div_eq_inv_mul]]
theorem aux_decl_476 (h : auxDef_11671) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : AuxNs6879.AuxNs6468 (J (Fin g) ℤ) (auxDef_12410 τ) := by
  refine ⟨fun y hy => ?_, fun N hN y y' hy hy' p => ?_, fun N hN x h0 hx => ?_⟩
  · rw [hy.eq, ← aux_lem_30961]; exact (h g 2 two_pos dvd_rfl τ hτ).1 _
  · rw [hy.eq, hy'.eq, ← aux_lem_30961, ← aux_lem_30961] at p
    obtain ⟨l, e⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.1 _ _ p
    refine ⟨_, AuxNs6879.aux_mem_lem_2402 l, ?_⟩
    rw [hy'.eq, e]; ext i; apply Complex.ext <;> simp [aux_decl_24, AuxNs6879.aux_eq_lem_4516, hy i]
  · obtain ⟨y, p⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.2.2 x h0 fun k P a b => hx k P a fun y hy => by
      rw [hy.eq, ← aux_lem_30961]; exact b _
    exact ⟨_, AuxNs6879.aux_lem_20546 y, aux_lem_30961 _ τ y ▸ p⟩
theorem of_matrix_lem_192 {a b : Type} (X : Matrix a b ℝ) : AuxNs6879.aux_sym_2331 (aux_sym_267 X) := fun _ _ => ofReal_im _

theorem aux_decl_3 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) : complexDef_571 := by
  intro g γ
  obtain ⟨τ₀, h0⟩ := (l1 g).2.2.2
  have hs := SymplecticGroup.mem_iff'.1 γ.2
  obtain ⟨e, h1, h2⟩ := AuxNs6879.complex_eq_zero_of_matrix_lem_2 (aux_sym_3970 l1 h0) hs
  refine ⟨e, fun h => h1 (AuxNs6879.aux_eq_lem_1797 l1 (N := 1) (Or.inl h)), fun τ hτ => ?_⟩
  obtain ⟨c, hc, h⟩ := AuxNs6879.complex_ne_zero_of_matrix_lem_3 (aux_sym_3970 l1 hτ) (aux_sym_3970 l1 (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ hτ).1) hs (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ hτ).2 h2
  refine ⟨c, hc, fun y => ?_⟩
  rw [aux_eq_lem_7025, AuxNs6879.aux_eq_lem_8692, ← AuxNs6879.eq_of_matrix_lem_619, AuxNs6879.aux_eq_lem_13068, h, aux_eq_lem_4476, show (aux_decl_24 fun i => (e i : ℝ) / 2) = (2 : ℂ)⁻¹ • aux_sym_7755 e by
    ext; simp [aux_decl_24, AuxNs6879.aux_eq_lem_4516, div_eq_inv_mul]]
theorem aux_lem_6866 (l1 : AuxNs382) (aux_sym_9946 : auxDef_13014) (hF : auxDef_11671) (aux_sym_8407 : aux_sym_10729) : auxDef_5661 := by
  intro g r σ T τ' u₀ hT m L₀ hL
  have h := (iff_of_ring_hom_complex_lem_5.1 m).2.2
  obtain ⟨κ, V⟩ := h.val
  obtain ⟨v', s', B, C, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := AuxNs6879.AuxNs3281.lift ⟨⟨_, _, aux_sym_3970 l1 m.src⟩, ⟨_, _, aux_sym_3970 l1 m.tgt⟩, h, V,
    aux_decl_476 hF m.src, aux_decl_476 hF m.tgt⟩ (of_matrix_lem_192 (aux_sym_4028 T)) (aux_sym_9323 T) hL
  obtain ⟨k, M⟩ := AuxNs6879.exists_of_matrix_lem_6 h (aux_sym_3970 l1 m.tgt) V.1 aux_sym_6135 (fun N hN => aux_iff_lem_1830.2 (by rw [aux_sym_1912 N hN])) a7
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 g r).2.1 τ' m.tgt (v'.map re) s' a2
  have e : aux_sym_267 (v'.map re) = v' := by ext i j; apply Complex.ext <;> simp [aux_sym_267, a1 i j]
  refine ⟨_, _, aux_lem_9935 l1 aux_sym_8407 hT c1 (by rw [auxDef_63, c2, aux_sym_10146, aux_sym_10046, e]; exact M), c2, fun N => by rw [aux_eq_lem_10275, aux_eq_lem_13265]; rfl,
    fun j => funext fun a => ?_⟩
  obtain ⟨a | a | a, rfl⟩ := (aux_sym_7858 g r).surjective a <;> simp [← aux_eq_lem_11182, aux_sym_5246, aux_sym_1455, a3, aux_sym_6438, Pi.single_apply, one_apply]
theorem aux_lem_162 (l1 : AuxNs382) (aux_sym_8407 : aux_sym_10729) (h : auxDef_5661) : aux_sym_5553 := by
  intro g r M hM G σ hσ T hT
  obtain ⟨τ', u₀, m, k, e, hk⟩ := G σ _ hT.2
  have h2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨T', u, m', -, p, q⟩ := h g r σ T τ' u₀ hT m _ h2
  have X := aux_sym_4537 aux_sym_8407 m'
  obtain ⟨k', hk', n, -⟩ := X.aux_sym_1319 aux_lem_30516 h2
  have z : σ (ex (1 / (2 * M ^ 2 : ℕ))) = ex ((1 : ℤ) / (2 * M ^ 2 : ℕ)) := by push_cast; exact hσ
  have e1 := aux_iff_lem_1830.1 (AuxNs6879.of_zmod_lem_180 (g := g) (AuxNs6879.zmod_eq_lem_229 h2 (a := k) (Eq.trans (by push_cast; exact hk.symm) z)))
  have e2 := AuxNs6879.zmod_eq_lem_229 h2 (hk'.symm.trans z)
  have aux_sym_7858 : aux_sym_6889 (aux_sym_7098 (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← aux_eq_lem_11182, Pi.single_apply, aux_sym_6889, aux_sym_7098] using congrFun (q j) (aux_sym_7858 g r (.inl i))
  have aux_sym_755 : aux_sym_2387 (aux_sym_7098 (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← aux_eq_lem_11182, Pi.single_apply, aux_sym_2387, aux_sym_7098] using congrFun (q j) (aux_sym_2832.aux_sym_7858 g r (.inr (.inl i)))
  have aux_sym_6595 : aux_sym_5246 (J (Fin g) ℤ) (AuxNs6879.aux_sym_92 g 1) (0 : aux_sym_8656 g r ℤ) 1 0 = 1 := by simp [aux_sym_5246, aux_sym_1455, AuxNs6879.aux_lem_22058]
  have c : AuxNs6879.aux_sym_2711 (2 * M ^ 2) (aux_sym_7098 (u (2 * M ^ 2))) 1 := aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 n).trans (by
    rw [← aux_sym_6595, aux_sym_7858, aux_sym_755, ← aux_eq_lem_10275, p, e, ← AuxNs6879.aux_sym_92]
    simp only [aux_sym_5246, AuxNs6879.aux_eq_lem_4576, AuxNs6879.eq_of_matrix_ring_hom_lem_16, AuxNs6879.eq_of_matrix_ring_hom_lem_13, eq_intCast, e1, e2]))
  obtain ⟨κ, hκ, V⟩ := X.am.val
  have f : ∀ y : aux_sym_6975 (g + r) → ℚ, (∀ a, ∃ n : ℤ, (n : ℚ) = M * y a) → σ (aux_sym_376 T y) = κ * aux_sym_376 T' y := fun y hy => by
    choose n hn using hy
    have hz : (M : ℂ) • (fun a => (y (aux_sym_2832.aux_sym_7858 g r a) : ℂ)) ∈ aux_sym_1357 _ :=
      ⟨n ∘ aux_sym_2832.aux_sym_7858 g r, funext fun a => show ((n _ : ℤ) : ℂ) = M * (y _ : ℂ) by exact_mod_cast hn _⟩
    rw [complex_eq_lem_115 aux_sym_8407 hT, complex_eq_lem_115 aux_sym_8407 m'.tgt, V M _ h2 dvd_rfl _ hz, AuxNs6879.eq_of_complex_lem_805 (aux_sym_3970 l1 m'.pure.tgt) (X.row _)
      (aux_sym_6595 ▸ AuxNs6879.of_matrix_lem_104 _ _ _ _ _) c dvd_rfl hz, map_one, one_mulVec]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨T', u, m', hT, m'.tgt, κ⁻¹, inv_ne_zero hκ, funext fun c => ?_⟩
  rw [Pi.smul_apply, co, co, f, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rintro (a | a) <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨(c.2 (.inl i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(c.2 (.inr i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · obtain ⟨_ | p, c⟩ := c
    · exact ⟨0, by simp⟩
    · exact ⟨if j = p.1.1 ∨ j = p.1.2 then -M else 0, by simp⟩

end aux_sym_2832.G
