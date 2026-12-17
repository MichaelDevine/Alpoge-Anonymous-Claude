import Proofs.MvPolynomial.MvpolyComplexNormNeZero
import Proofs.Matrix.MatrixComplexDeriv5

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open AuxNs2315 Filter Topology

private theorem aux_lem_10226 {ι : Type} [Finite ι] {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {p : ι → V (Fin g)}
    (hp : ∀ x, AuxNs56 L (p x) 0) : ∃ (S : Type) (_ : Fintype S) (δ : S → AuxNs4456 (Fin g)), (∀ s, (δ s).AuxNs90) ∧
      ∀ γ : AuxNs4456 (Fin g), γ.AuxNs90 → ∃ s, ∀ Ω, aux_sym_4990 Ω → ∀ x, γ.auxDef_10582 Ω (p x) none = (δ s).auxDef_10582 Ω (p x) none := by
  let Φ (γ : AuxNs4456 (Fin g)) (x : ι) (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // aux_sym_4990 Ω}) : ℂ := γ.auxDef_10582 Ω (p x) none
  have fin : (Φ '' {γ | γ.AuxNs90}).Finite := by
    refine (Set.Finite.pi' fun _ : ι => Set.finite_range
      fun (q : aux_sym_6119 (Fin g) L × Polynomial.nthRootsFinset (4 * L) (1 : ℂ))
        (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // aux_sym_4990 Ω}) => q.2 * aux_sym_3864 Ω.1 (aux_sym_283 q.1) none).subset ?_
    rintro _ ⟨γ, -, rfl⟩ x
    obtain ⟨b, η, hη, h⟩ := γ.aux_eq_lem_1766 aux_lem_27458 hL h₂ (hp x)
    exact ⟨(b, ⟨η, (Polynomial.mem_nthRootsFinset (by omega) 1).2 hη⟩), funext fun Ω => (h Ω Ω.2 none).symm⟩
  refine ⟨_, fin.fintype, fun s => s.2.choose, fun s => s.2.choose_spec.1, fun γ hγ => ⟨⟨Φ γ, γ, hγ, rfl⟩, ?_⟩⟩
  intro Ω h_step_54887 x
  exact (congrFun (congrFun (Exists.choose_spec (⟨γ, hγ, rfl⟩ : Φ γ ∈ Φ '' {γ | γ.AuxNs90})).2 x) ⟨Ω, h_step_54887⟩).symm

private theorem AuxNs4456.aux_sym_9908.complex_ne_zero_of_matrix_lem_15 {γ : AuxNs4456 (Fin g)} {W : Matrix (Fin g) (Fin g) ℂ} (h : γ.aux_sym_9908 Ω W)
    (hW : aux_sym_4990 W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, aux_sym_4578 Ω a = c * γ.auxDef_10582 W a none := by
  obtain ⟨c, hc, h, -⟩ := h
  exact ⟨c, hc, fun a => by rw [h, AuxNs4456.auxDef_10582, (aux_lem_27458 g W hW _).1, mul_assoc]⟩

private theorem complex_ne_zero_of_matrix_lem_14 {γ δ : AuxNs4456 (Fin g)} {W Z : Matrix (Fin g) (Fin g) ℂ} (h : γ.aux_sym_9908 Ω W)
    (hW : aux_sym_4990 W) (h' : δ.aux_sym_9908 Ω Z) (aux_sym_5944 : aux_sym_4990 Z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, γ.auxDef_10582 W a none = c * δ.auxDef_10582 Z a none := by
  obtain ⟨c, hc, e⟩ := h.complex_ne_zero_of_matrix_lem_15 hW
  obtain ⟨d, hd, e'⟩ := h'.complex_ne_zero_of_matrix_lem_15 aux_sym_5944
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ hc]⟩

private theorem AuxNs4456.complex_norm_eq_lem_49 (γ : AuxNs4456 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (b : aux_sym_6119 (Fin g) M) :
    ∃ (a : aux_sym_6119 (Fin g) M) (η : ℂ), ‖η‖ = 1 ∧ ∀ Ω, aux_sym_4990 Ω → γ.auxDef_10582 Ω (aux_sym_283 a) none = η * aux_sym_4578 Ω (aux_sym_283 b) := by
  obtain ⟨a, ha⟩ := γ.aux_exists_lem_553 hM h₂ (aux_lem_13716 hM dvd_rfl b)
  obtain ⟨η, hη, -, h⟩ := ha.complex_norm_eq_lem_9 aux_lem_27458
  exact ⟨a, γ.phase (aux_sym_283 a) * η, by rw [norm_mul, γ.aux_sym_9126, hη, one_mul], fun Ω h_step_54887 => by
    rw [AuxNs4456.auxDef_10582, h Ω h_step_54887, (aux_lem_27458 g Ω h_step_54887 _).1, mul_assoc]⟩

private theorem AuxNs4456.aux_exists_lem_351 (γ : AuxNs4456 (Fin g)) {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {a : V (Fin g)}
    (ha : AuxNs56 L a 0) : ∃ B, AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 L ξ)} B fun ξ => γ.auxDef_10582 (aux_decl_145 L ξ) a none := by
  obtain ⟨b, η, hη, h⟩ := γ.aux_eq_lem_1766 aux_lem_27458 hL h₂ ha
  refine ⟨_, ((aux_lem_2177 g L b none).aux_lem_195 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * L, by omega, hη⟩)).congr
    fun ξ hξ => ?_⟩
  rw [h _ hξ, Option.elim, one_mul]

private theorem AuxNs4456.aux_exists_lem_24 (γ : AuxNs4456 (Fin g)) {χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M} (hχ : AuxNs1392 χ) :
    ∃ c, AuxNs56 2 (γ.map (aux_sym_283 (χ c))) (aux_decl_185 4 (1, 0)) := by
  obtain ⟨c, hc⟩ := hχ (γ.map.symm (aux_decl_185 4 (1, 0))) <| (γ.fld_2461 _ _ _).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (aux_iff_lem_286.2 ⟨_, rfl⟩).trans (γ.map_zero.aux_sym_339 four_ne_zero (by norm_num)).symm
  exact ⟨c, by simpa only [Equiv.apply_symm_apply] using (γ.fld_2461 _ _ _).2 hc⟩

theorem matrix_complex_lem_6 (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) (r : aux_sym_6119 (Fin g) (M * k)) :
    AuxNs1399 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | aux_sym_4990 d.1} (fun d a => d.2 * aux_sym_1156 M d.1 a)
      fun d => d.2 * aux_sym_1156 (M * k) d.1 r := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have aux_sym_7933 : M * k ≠ 0 := mul_ne_zero hM hk
  have l₂ : Even (M * k) := h₂.mul_right k
  have p₁ (a : aux_sym_6119 (Fin g) M) : AuxNs56 (M * k) (aux_sym_283 a) 0 := aux_lem_13716 aux_sym_7933 (dvd_mul_right M k) a
  have p₂ (b : aux_sym_6119 (Fin g) (M * k)) : AuxNs56 (M * k) (aux_sym_283 b) 0 := aux_lem_13716 aux_sym_7933 dvd_rfl b
  obtain ⟨S, _, δ, mod, all⟩ := aux_lem_10226 (p := Sum.elim aux_sym_283 aux_sym_283) aux_sym_7933 l₂ (Sum.rec p₁ p₂)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have aux_sym_7579 : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs143 Ω → AuxNs734 (2 / R) Ω := hR ▸ (matrix_complex_lem_24 g).fld_801
  let X : AuxNs1350 (Sym2 (Fin g)) (aux_sym_6119 (Fin g) M) (aux_sym_6119 (Fin g) (M * k)) S 1 :=
    { domain := {ξ | aux_sym_4990 (aux_decl_145 (M * k) ξ)}
      reduced := {ξ | AuxNs143 (aux_decl_145 (M * k) ξ)}
      null := fun s ξ a => (δ s).auxDef_10582 (aux_decl_145 (M * k) ξ) (aux_sym_283 a) none
      form := fun s ξ b => (δ s).auxDef_10582 (aux_decl_145 (M * k) ξ) (aux_sym_283 b) none
      size := fun ξ => matrixComplexSumDef_3 (aux_decl_145 (M * k) ξ)
      isOpen := complex_lem_76
      isPreconnected := complex_lem_195
      fld_1919 := fun ξ hξ => AuxNs143.aux_sym_5808 hξ
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_55 hξ ht
      aux_sym_9383 := fun s a => (δ s).aux_exists_lem_351 aux_sym_7933 l₂ (p₁ a)
      aux_sym_4736 := fun s b => (δ s).aux_exists_lem_351 aux_sym_7933 l₂ (p₂ b)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := (mod s').1 Ω h₁
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 aux_sym_7933 k₁.1
        obtain ⟨c, hc, e⟩ := complex_ne_zero_of_matrix_lem_14 h₃ hξ k₃ k₁
        exact ⟨aux_sym_444, k₁, c, hc, funext fun a => e _, funext fun b => by rw [pow_one]; exact e _⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := aux_lem_15611 h₁
        obtain ⟨γ, k₃, k₄⟩ := aux_lem_17252 g Ω W h₁ k₂
        obtain ⟨t, ht⟩ := all γ k₃
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 aux_sym_7933 k₁.symm
        obtain ⟨c, hc, e⟩ := complex_ne_zero_of_matrix_lem_14 h₃ hξ k₄ k₁.aux_sym_5808
        refine ⟨t, aux_sym_444, k₁, c, hc, funext fun a => (e _).trans (congrArg (c * ·) (ht _ k₁.aux_sym_5808 (.inl a))),
          funext fun b => ?_⟩
        rw [pow_one]
        exact (e _).trans (congrArg (c * ·) (ht _ k₁.aux_sym_5808 (.inr b)))
      upper := by
        refine ⟨(M * k) ^ 2 * (2 * g + 2) * R, (10 * R) ^ (g + 1), {ξ | AuxNs734 (1 / R) (aux_decl_145 (M * k) ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => AuxNs734.aux_sym_178 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift aux_sym_7579 hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have aux_sym_2926 (a) : ‖(δ s).auxDef_10582 (aux_decl_145 (M * k) ξ) a none‖ ≤ (10 * R) ^ (g + 1) := by
          rw [AuxNs4456.auxDef_10582, norm_mul, (δ s).aux_sym_9126, one_mul]
          exact aux_lem_14184 g R _ aux_sym_7579 hξ _ _
        exact ⟨fun a => aux_sym_2926 _, fun b => aux_sym_2926 _⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := AuxNs143.norm_le_lem_257 hξ hL
        obtain ⟨a, η, hη, e⟩ := (δ s).complex_norm_eq_lem_49 hM h₂ b
        exact ⟨a, by rwa [e _ (AuxNs143.aux_sym_5808 hξ), norm_mul, hη, one_mul]⟩
      compact := fun t => ⟨_, complex_compact_mem_of_matrix_lem aux_sym_7933 (compact_le_lem_4 g t), fun ξ hξ => hξ.1.aux_sym_5808,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      complex_fld_3 := fun s ξ hξ u v hd => by
        refine aux_eq_zero_lem_1204 aux_sym_7933 (AuxNs143.eq_zero_of_complex_deriv_lem_16 hξ hL (of_complex_lem_542 v) (c := u) fun b => ?_)
        obtain ⟨a, η, hη, e⟩ := (δ s).complex_norm_eq_lem_49 hM h₂ b
        have aux_sym_5940 : η ≠ 0 := norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
        have line : ContinuousAt (fun t : ℂ => ξ + t • v) 0 := by fun_prop
        have aux_sym_3679 : ∀ᶠ t : ℂ in 𝓝 0, aux_sym_4990 (aux_decl_145 (M * k) (ξ + t • v)) :=
          line.eventually (complex_lem_76.mem_nhds (by simpa using AuxNs143.aux_sym_5808 hξ))
        have k := (hd a).const_mul η⁻¹
        rw [e _ (AuxNs143.aux_sym_5808 hξ), mul_left_comm u, inv_mul_cancel_left₀ aux_sym_5940] at k
        refine k.congr_of_eventuallyEq (aux_sym_3679.mono fun t ht => ?_)
        simp only [e _ ht, inv_mul_cancel_left₀ aux_sym_5940, ← eq_of_complex_lem_1064] }
  by_cases h_step_54887 : ∃ Ω : Matrix (Fin g) (Fin g) ℂ, aux_sym_4990 Ω
  swap
  · exact ⟨1, Polynomial.monic_one, fun d hd => (h_step_54887 ⟨_, hd⟩).elim⟩
  obtain ⟨Ω, h_step_54887⟩ := h_step_54887
  obtain ⟨γ, hγ, -⟩ := aux_lem_17252 g Ω Ω h_step_54887 .refl
  obtain ⟨s, -⟩ := all γ hγ
  have back (Ω) (h_step_54887 : aux_sym_4990 Ω) : ∃ ξ, aux_sym_4990 (aux_decl_145 (M * k) ξ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a, aux_sym_4578 Ω a = c * (δ s).auxDef_10582 (aux_decl_145 (M * k) ξ) a none := by
    obtain ⟨W, hW, h⟩ := (mod s).1 Ω h_step_54887
    obtain ⟨ξ, rfl⟩ := eq_of_matrix_complex_lem_190 aux_sym_7933 hW.1
    exact ⟨ξ, hW, h.complex_ne_zero_of_matrix_lem_15 hW⟩
  obtain ⟨χ, hχ, aux_sym_551⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM h₄ h_step_54887
  have decay : X.auxDef_2499 χ (Real.pi / (32 * (g + 1).factorial)) := by
    refine ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := (δ t).aux_exists_lem_24 hχ
    refine ⟨c, le_trans (le_of_eq ?_) (AuxNs143.norm_exp_le_lem_12 hξ hc)⟩
    change ‖(δ t).auxDef_10582 _ _ none‖ = _
    rw [AuxNs4456.auxDef_10582, norm_mul, (δ t).aux_sym_9126, one_mul, (aux_lem_27458 g _ (AuxNs143.aux_sym_5808 hξ) _).1]
  refine (X.aux_lem_3652 one_ne_zero decay (by positivity) s ?_ r).transfer MvPolynomial.X fun d hd => ?_
  · obtain ⟨ξ, hξ, c, -, e⟩ := back Ω h_step_54887
    exact ⟨ξ, hξ, fun a => right_ne_zero_of_mul (e _ ▸ aux_sym_551 a)⟩
  · obtain ⟨ξ, hξ, c, hc, e⟩ := back d.1 hd
    refine ⟨(ξ, d.2 * Units.mk0 c hc), hξ, ?_, fun a => ?_⟩
    · simp only [X, aux_sym_1156, e, pow_one, Units.val_mul, Units.val_mk0, mul_assoc]
    · simp only [X, aux_sym_1156, e, aeval_X, Units.val_mul, Units.val_mk0, mul_assoc]

end AuxNs4304
