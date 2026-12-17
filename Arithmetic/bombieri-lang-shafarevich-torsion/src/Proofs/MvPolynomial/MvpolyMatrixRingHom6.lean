import Proofs.Matrix.MatrixDetRingHomEq4
import Proofs.MvPolynomial.MvpolyMatrixTrace3
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def ringHomComplexDef_62 : Prop := ∀ g, AuxNs1460 fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ aux_sym_5808 g, ∃ τ' ∈ aux_sym_5808 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : aux_sym_6975 g → ℤ, σ (aux_sym_5344 τ fun i => (y i : ℚ) / L) =
      κ * aux_sym_5344 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem aux_eq_lem_8411 {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := eq_of_ring_hom_complex_lem_13 h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem aux_lem_10103 (a b : ℤ) : aux_sym_92 g a * aux_sym_92 g b = aux_sym_92 g (a * b) := by simp [aux_sym_92, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem of_zmod_lem_180 {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : aux_sym_2711 N (aux_sym_92 g a) (aux_sym_92 g b) := by
  have : aux_sym_7793 N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = aux_sym_7793 N (b • 1) := by rw [aux_eq_lem_2107, aux_eq_lem_2107, h]
  rw [aux_iff_lem_1224]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem aux_eq_lem_8622 (k : ℤ) : (aux_sym_92 g k)ᵀ * J (Fin g) ℤ * aux_sym_92 g k = k • J (Fin g) ℤ := by
  simp [aux_sym_92, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem aux_lem_30606 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : aux_sym_2711 N (aux_sym_92 g k * aux_sym_92 g k') 1 := by
  rw [aux_lem_10103, ← aux_lem_22058]
  have := eq_of_ring_hom_complex_lem_13 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact of_zmod_lem_180 (zmod_eq_lem_229 hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem eq_of_complex_lem_504 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℂ) : auxDef_12410 τ (-y) = auxDef_12410 τ y := by
  rw [auxDef_12410, auxDef_12410, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem aux_eq_lem_4366 (M : ℕ) (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) : aux_sym_9136 M τ c = auxDef_12410 τ ((M : ℂ)⁻¹ • aux_sym_7755 fun i => (c i : ℕ)) := by
  rw [← aux_eq_lem_7650, aux_sym_9136]; simp
theorem aux_sym_3705 {M : ℕ} (hM : 0 < M) (m : aux_sym_6975 g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • aux_sym_7755 m ∈ aux_sym_1357 (aux_sym_6975 g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact aux_mem_lem_2402 m

theorem aux_sym_4574 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (hB : auxDef_369) (hC : ringHomComplexDef_62) : auxDef_7294 := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have h_step_14446 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have h_step_17453 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_step_14446 h) 2)
  have aux_sym_9303 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => eq_of_ring_hom_complex_lem_43 σ (hL2 n)
  have : ∀ n, ∃ t ∈ aux_sym_5808 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ aux_sym_1357 (aux_sym_6975 g) →
      σ (auxDef_12410 τ y) = s * auxDef_12410 t (aux_sym_9701 (aux_sym_92 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [aux_eq_lem_7650, aux_eq_lem_7650, ← eq_of_matrix_lem_315, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs aux_sym_6589 using this
  have : ∀ n, ∃ δ : AuxNs196 g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ aux_sym_2711 (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, auxDef_12410 (t (n + 1)) y = κ * auxDef_12410 (t n) (aux_sym_9701 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := eq_of_ring_hom_complex_lem_43 σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ aux_sym_1357 (aux_sym_6975 g) → σ (auxDef_12410 τ (aux_sym_9701 (aux_sym_92 g k') *ᵥ z)) = s m * auxDef_12410 (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (aux_lem_30606 (hL2 n) (aux_eq_lem_8411 (hL2 m) (h_step_17453 hm) (hk m)) hk').complex_eq_of_matrix_lem_55 dvd_rfl hz
        rw [aux_sym_6589 m _ (mem_of_matrix_complex_lem_14 _ (aux_sym_5266 (h_step_14446 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (aux_sym_3970 l1 (ht m)).aux_sym_5201 hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, aux_eq_lem_4366, aux_eq_lem_4366, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (aux_sym_3705 (hL n) _), a (n + 1) n.le_succ _ (aux_sym_3705 (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := aux_lem_12720 l1 aux_sym_1247 γ (ht (n + 1)) (aux_eq_lem_1797 l1 (B.aux_sym_6874 γ hγ))
    rw [← e] at h
    have aux_sym_2720 := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.aux_sym_6874 γ hγ with c | c
    · exact ⟨γ.1, aux_sym_2720, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using aux_sym_2720, aux_iff_lem_1224.2 (by rw [map_neg, aux_iff_lem_1224.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, eq_of_complex_lem_504, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → AuxNs196 g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have aux_sym_918 : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, auxDef_12410 (t n) y = c * auxDef_12410 (t 0) (aux_sym_9701 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → AuxNs196 g ℤ := fun n => P n * aux_sym_92 g (k n)
  have v1 : ∀ a b, a ≤ b → aux_sym_2711 (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : aux_sym_7793 (2 * Lv a) (P a) = aux_sym_7793 (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, aux_iff_lem_1224.1 ((d2 b).aux_sym_339 (Nat.mul_dvd_mul_left 2 (h_step_14446 h))), map_one, mul_one]
    have h2 := (of_zmod_lem_180 (g := g) (zmod_eq_lem_229 (hL2 a) ((hk a).symm.trans (aux_eq_lem_8411 (hL2 b) (h_step_17453 h) (hk b))))).aux_sym_339 (aux_sym_9303 a)
    rw [aux_iff_lem_1224, map_mul, map_mul, h1, aux_iff_lem_1224.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ aux_sym_1357 (aux_sym_6975 g) → σ (auxDef_12410 τ y) = s 0 * auxDef_12410 (t 0) (aux_sym_9701 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := aux_sym_918 n
    have a : ∀ y, (Lv n : ℂ) • y ∈ aux_sym_1357 (aux_sym_6975 g) → σ (auxDef_12410 τ y) = s n * c * auxDef_12410 (t 0) (aux_sym_9701 (v n) *ᵥ y) := fun y hy => by
      rw [aux_sym_6589 n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.aux_sym_4076 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [aux_eq_lem_4366, ← map_ne_zero σ] at h0
    have hy := aux_sym_3705 hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).complex_eq_of_matrix_lem_55 (N := M) (by simp [Lv]) hy
    have a1 := aux_sym_6589 0 _ (aux_sym_5266 (hML 0) hy)
    have a2 := a _ (aux_sym_5266 (hML n) hy)
    rw [← one_mul (aux_sym_92 g (k 0)), ← P0, e, (aux_sym_3970 l1 (ht 0)).aux_sym_5201 (mem_of_matrix_complex_lem_14 _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let aux_sym_9982 : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have aux_sym_7635 : ∀ N, 0 < N → N ∣ 2 * Lv (aux_sym_9982 N) := fun N hN => by
    simp only [aux_sym_9982]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (aux_sym_9982 N), iff_of_ring_hom_complex_lem_5.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (aux_sym_9982 N),
    aux_eq_lem_8411 (hL2 _) ((aux_sym_7635 N hN).trans (aux_sym_9303 _)) (hk _), aux_iff_lem_1224.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (aux_sym_5266 ?_ hy)⟩, k 0, by simp [aux_sym_9982, v, P0, aux_sym_92], ?_⟩
  · rcases le_total (aux_sym_9982 N) (aux_sym_9982 N') with h | h
    · exact (v1 _ _ h).aux_sym_339 (aux_sym_7635 N (Nat.pos_of_dvd_of_pos b a))
    · exact aux_iff_lem_1224.2 (aux_iff_lem_1224.1 ((v1 _ _ h).aux_sym_339 (b.trans (aux_sym_7635 N' a)))).symm
  · calc _ = (aux_sym_92 g (k (aux_sym_9982 N)))ᵀ * ((P (aux_sym_9982 N))ᵀ * J (Fin g) ℤ * P (aux_sym_9982 N)) * aux_sym_92 g (k (aux_sym_9982 N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(aux_sym_918 _).1, aux_eq_lem_8622]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (aux_sym_7635 N' a)))
  · have := aux_eq_lem_8411 (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (aux_sym_9303 0)) (hk 0)
    exact_mod_cast this

theorem aux_sym_6280 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (h1 : auxDef_7294) (τ τ' : aux_sym_3628 g) (u : ℕ → AuxNs196 g ℤ) (h : AuxNs1714 σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : aux_sym_3628 g) (hτ₁ : τ₁ ∈ aux_sym_5808 g) : ∃ τ₁' u₁, AuxNs1714 σ τ₁ τ₁' u₁ ∧ AuxNs1940 N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_110 (aux_sym_3970 l1 h.src) (aux_sym_3970 l1 h.src) (aux_sym_3970 l1 m.tgt) (aux_sym_3970 l1 h.tgt)
    (iff_of_ring_hom_complex_lem_5.1 m).2.2 (iff_of_ring_hom_complex_lem_5.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace aux_sym_8407 : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using aux_sym_8407
  obtain ⟨w, aux_sym_4542, hw⟩ := (iff_of_ring_hom_complex_lem_5.1 m).2.2.aux_decl_130 (aux_sym_3970 l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (aux_sym_4542.trans (iff_of_ring_hom_complex_lem_5.1 h).2.2).val
  have hχ := eq_of_matrix_complex_lem_8 (aux_sym_3970 l1 m.tgt) (aux_sym_3970 l1 h.tgt) aux_sym_8407 (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : aux_sym_2711 (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := aux_iff_lem_1224.2 (by
      rw [map_mul, ← mul_one (u _), aux_iff_lem_1224.1 (aux_sym_6691 _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, aux_sym_3994⟩ := this.complex_eq_of_matrix_lem_55 dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [aux_sym_3994, (aux_sym_3970 l1 h.tgt).aux_sym_5201 (mem_of_matrix_complex_lem_14 _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (aux_sym_1992 l1 aux_sym_1247 g).1 _ _ _ _ _ _ _ m₁ (ring_hom_complex_lem_4 l1 aux_sym_1247 ⟨B, SymplecticGroup.mem_iff'.2 aux_sym_8407⟩ m₁.tgt hχ),
    aux_iff_lem_1224.2 ?_⟩
  have a := (of_zmod_lem_180 (g := g) (zmod_eq_lem_229 hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).aux_sym_339 hd
  rw [← mul_one (u N), aux_iff_lem_1224.1 (aux_sym_6691 N hN), map_mul, map_mul, aux_iff_lem_1224.1 (m.aux_sym_6375 N _ hM2 hd), aux_iff_lem_1224.1 (m₁.aux_sym_6375 N _ hM2 hd),
    e, e₁]
  exact congrArg _ (aux_iff_lem_1224.1 a)

theorem aux_lem_30812 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℚ) (m : aux_sym_6975 g → ℤ) : aux_sym_5344 τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * aux_sym_5344 τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + aux_sym_7755 m := by ext i; simp [aux_eq_lem_4516]
  rw [aux_eq_lem_7111, aux_eq_lem_7111, this, eq_of_complex_lem_205, aux_sym_4076, ← aux_lem_32162, aux_eq_lem_13844]
  congr 2
  simp only [dotProduct, aux_eq_lem_4516, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem complex_le_lem_51 (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (complexDef_327 M : Set (aux_sym_3628 g → ℂ)) ⊆ complexDef_327 M' ∧ aux_sym_472 g M' ≤ aux_sym_472 g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : aux_sym_6119 g M → aux_sym_6119 g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, aux_sym_9136 (M * e) τ ∘ φ = aux_sym_9136 M τ := fun τ => by
    ext c; simp only [aux_sym_9136, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end aux_sym_9078.AuxNs6879
