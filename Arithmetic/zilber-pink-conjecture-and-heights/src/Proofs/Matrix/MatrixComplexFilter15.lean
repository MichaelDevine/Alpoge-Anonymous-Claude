import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero5
import Proofs.Valuation.ValuationMatrixAlgHom
import Proofs.Matrix.MatrixPrimeComplexEq
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open aux_sym_9078.aux_sym_6091.R (aux_lem_11374 aux_lem_30787)
open aux_sym_2832.aux_sym_6397 (wt pp aux_sym_6534)

theorem aux_lem_11882 {L : ℕ} (hL : 0 < L) {a : AuxStruct24 (g + r)} {o : aux_sym_6554 r} (h : wt a = aux_sym_6534 o) : aux_sym_5109 L a :=
  ⟨o, 1, by rw [abs_one]; exact_mod_cast hL, fun j => by rw [Int.cast_one, one_mul, ← aux_sym_2832.aux_sym_6397.aux_eq_lem_12499, ← h]; rfl⟩
theorem aux_sym_7558 (i : aux_sym_6975 (g + r)) : wt (Pi.single i 1 : AuxStruct24 (g + r)) = 0 ∨
    ∃ p, i = aux_sym_7858 g r (.inr (.inr p)) ∧ wt (Pi.single i 1 : AuxStruct24 (g + r)) = Pi.single p 1 := by
  by_cases h : ∃ p, i = aux_sym_7858 g r (.inr (.inr p))
  · obtain ⟨p, rfl⟩ := h
    exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  · exact .inl (funext fun j => Pi.single_eq_of_ne (fun e => h ⟨j, e.symm⟩) _)
theorem aux_lem_17769 {L : ℕ} (hL : 0 < L) (h2 : IsCoprime (2 : ℤ) L) {A : AuxNs196 (g + r) ℤ}
    (s : aux_sym_4569 L (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A)) (h : ∀ a, aux_sym_5109 L a → (L : ℤ) ∣ aux_sym_251 (A *ᵥ a) a) : aux_sym_4569 L A := by
  have aux_sym_2220 : ∀ a b, (L : ℤ) ∣ aux_sym_251 (A *ᵥ a) b - aux_sym_251 (A *ᵥ b) a := fun a b => by
    have : aux_sym_251 (A *ᵥ a) b - aux_sym_251 (A *ᵥ b) a = a ⬝ᵥ (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A) *ᵥ b := by
      rw [aux_sym_9078.aux_sym_6397.aux_eq_lem_10861 a, sub_neg_eq_add, aux_sym_251, aux_sym_251, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Aᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  have l1 : ∀ i, aux_sym_5109 L (Pi.single i 1 : AuxStruct24 (g + r)) := fun i => by
    rcases aux_sym_7558 i with e | ⟨p, -, e⟩
    · exact aux_lem_11882 (o := none) hL e
    · obtain ⟨o, ho⟩ := aux_sym_2832.aux_sym_6397.aux_eq_lem_10087 p; exact aux_lem_11882 hL (e.trans ho.symm)
  have aux_sym_1247 : ∀ i j, i ≠ j → aux_sym_5109 L (Pi.single i 1 + Pi.single j 1 : AuxStruct24 (g + r)) := fun i j hij => by
    rcases aux_sym_7558 i with e | ⟨p, rfl, e⟩ <;> rcases aux_sym_7558 j with e' | ⟨p', rfl, e'⟩
    · exact aux_lem_11882 (o := none) hL (by rw [map_add, e, e', add_zero]; rfl)
    · obtain ⟨o, ho⟩ := aux_sym_2832.aux_sym_6397.aux_eq_lem_10087 p'; exact aux_lem_11882 hL (by rw [map_add, e, e', zero_add, ho])
    · obtain ⟨o, ho⟩ := aux_sym_2832.aux_sym_6397.aux_eq_lem_10087 p; exact aux_lem_11882 hL (by rw [map_add, e, e', add_zero, ho])
    · obtain ⟨o, ho⟩ := aux_sym_2832.aux_sym_6397.aux_eq_lem_4948 (i := p) (i' := p') fun e => hij (e ▸ rfl)
      exact aux_lem_11882 hL (by rw [map_add, e, e', ho])
  have b : ∀ i j, (L : ℤ) ∣ aux_sym_251 (A *ᵥ Pi.single j 1) (Pi.single i 1) := fun i j => by
    by_cases e : j = i
    · rw [e]; exact h _ (l1 i)
    have k := dvd_add (dvd_sub (dvd_sub (h _ (aux_sym_1247 j i e)) (h _ (l1 i))) (h _ (l1 j))) (aux_sym_2220 (Pi.single j 1) (Pi.single i 1))
    refine h2.symm.dvd_of_dvd_mul_left ?_
    convert k using 1
    simp only [mulVec_add, aux_sym_9078.aux_sym_6397.aux_eq_lem_9358, aux_sym_9078.aux_sym_6397.aux_eq_lem_2747]
    ring
  intro i j
  have := aux_sym_9078.aux_sym_6397.aux_lem_24424 (l := L) (d := A *ᵥ Pi.single j 1) (fun x => by
    rw [aux_sym_9078.aux_sym_6397.aux_eq_lem_10861, dvd_neg, aux_sym_251, dotProduct_mulVec]
    refine Finset.dvd_sum (s := Finset.univ) fun i _ => Dvd.dvd.mul_right ?_ _
    have := b i j
    rwa [aux_sym_251, dotProduct_mulVec, dotProduct_single, mul_one] at this) i
  simpa using this

theorem of_complex_lem_441 (hA : auxDef_5434) (H : auxDef_1105) (lw : Lw g M) {c₀ : aux_sym_6119 g M} {τ : ℂ → aux_sym_3628 (g + r)} {R : aux_sym_5458 (g + r)} {e L : ℕ}
    (hR : AuxStruct23 M R) (sq : (R.1 - 1) * (R.1 - 1) = 0) (aux_sym_7933 : 0 < L) (aux_sym_3979 : IsCoprime (2 * M : ℤ) L)
    (hu : ∀ u ∈ AuxNs14, τ u ∈ aux_sym_10858 g r ∧ aux_sym_2832.co M (τ u) (none, c₀) ≠ 0 ∧ τ (u + e) = aux_sym_47 R.1 (τ u)) {s₀ ρ : ℚ} {μ k : ℤ} {D : ℕ}
    (hm : s₀ * e = μ) {a : AuxStruct24 (g + r)} {η : AuxStruct24 g} (h_step_29242 : complexTendstoNhdsDef_5 (fun u => aux_sym_2578 L c₀ (τ u) ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η)) ρ)
    (e1 : D * ρ = k * s₀) : aux_sym_10966 L (R.1 - 1) (-2 * μ) a D k := by
  have M0 := aux_lt_lem_882 lw
  obtain ⟨q, hq⟩ : 4 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
  obtain ⟨-, pm, κ, hκ⟩ := hA g r M lw c₀ R hR.1 fun a b => dvd_trans (by norm_num) (hR.2 a b)
  have aux_sym_6643 : ∀ x, wt ((R.1 - 1) *ᵥ x) = 0 := fun x => funext fun j => by
    rw [sub_mulVec, one_mulVec]; exact sub_eq_zero.2 (aux_eq_lem_9370 (pm L) x j)
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq aux_sym_6643 ⊢
  have up : ∀ n : ℕ, ∀ u ∈ AuxNs14, u + n ∈ AuxNs14 := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ AuxNs14, aux_sym_2578 L c₀ (τ u) x =
      (aux_sym_7288.aux_sym_9820 M ^ κ) ^ n * aux_sym_2578 L c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hu _ (up (n * e) u a)
      rw [ih, (hκ _ aux_sym_8407 aux_sym_6691 L aux_sym_7933).1, ← aux_sym_5404, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have aux_sym_7014 : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := aux_sym_9078.aux_sym_6091.R.aux_eq_lem_2796 M0
  generalize hx : (4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η = x at h_step_29242
  have l1 : (L : ℂ) ≠ 0 := by exact_mod_cast aux_sym_7933.ne'
  obtain ⟨c, hc⟩ := AuxNs2418.eq_of_complex_lem_1089 (w := (4 * q ^ 2 * aux_sym_251 (ν *ᵥ x) x : ℤ) / L) (T := 8 * M ^ 2 * L * e) h_step_29242 fun u a => by
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := hu _ (up (8 * M ^ 2 * L * e) u a)
    rw [it (8 * M ^ 2 * L) x u a, pow_right_comm, pow_mul, aux_sym_7014, one_pow, one_pow, one_mul,
      (aux_sym_2832.aux_sym_6397.aux_lem_32302 H aux_sym_7933.ne' aux_sym_8407 aux_sym_6691).1.aux_sym_110 x (((M : ℤ) ^ 2) • pp (ν *ᵥ x)) (by rw [map_smul]; push_cast; module)
        (by rw [map_smul, aux_sym_6643, smul_zero]), aux_sym_9078.aux_sym_6397.aux_eq_lem_6916, aux_sym_10798]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have aux_sym_7858 : 8 * M ^ 2 * μ * L ^ 2 * k = D * (L * c - 4 * q ^ 2 * aux_sym_251 (ν *ᵥ x) x) := by
    have l1 : (L : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * L ^ 2 * e * e1 - 8 * M ^ 2 * L ^ 2 * k * hm
  refine ⟨4 * q ^ 2 * (8 * aux_sym_251 (ν *ᵥ a) (aux_decl_220 η) + 8 * aux_sym_251 (ν *ᵥ aux_decl_220 η) a + 4 * L * aux_sym_251 (ν *ᵥ aux_decl_220 η) (aux_decl_220 η)) - c,
    (2 * M) ^ 2, aux_sym_3979.pow_left, ?_⟩
  rw [← hx] at aux_sym_7858
  simp only [mulVec_add, mulVec_smul, aux_sym_9078.aux_sym_6397.aux_eq_lem_9358, aux_sym_9078.aux_sym_6397.aux_eq_lem_2747, aux_sym_9078.aux_sym_6397.aux_eq_lem_6916, aux_sym_9078.aux_sym_6397.aux_eq_lem_12349, hq] at aux_sym_7858 ⊢
  push_cast at aux_sym_7858 ⊢
  linear_combination -aux_sym_7858
theorem aux_lem_13886 {L D : ℕ} {N N' : AuxNs196 (g + r) ℤ} {s s' k : ℤ} {a : AuxStruct24 (g + r)} (aux_sym_1531 : 0 < D) (h : aux_sym_10966 L N s a D k)
    (h' : aux_sym_10966 L N' s' a D k) : (L : ℤ) ∣ aux_sym_251 ((s' • N - s • N') *ᵥ a) a := by
  obtain ⟨b, t, h1, h2⟩ := h
  obtain ⟨b', t', aux_sym_5336, aux_sym_5555⟩ := h'
  refine (h1.mul_left aux_sym_5336).symm.dvd_of_dvd_mul_left ⟨t * s * b' - t' * s' * b, mul_left_cancel₀
    (show (D : ℤ) ≠ 0 by positivity) ?_⟩
  simp only [sub_mulVec, smul_mulVec, aux_sym_9078.aux_sym_6397.aux_eq_lem_3595, aux_sym_9078.aux_sym_6397.aux_eq_lem_6916]
  linear_combination t * s * aux_sym_5555 - t' * s' * h2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x z : Γ} {ρ σ : ℚ}
def aux_sym_7121 (γ x : Γ) (ρ : ℚ) : Prop := ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d * ρ = a ∧ x ^ d = γ ^ a
theorem aux_iff_lem_832 (h0 : 0 < γ) (h1 : γ ≠ 1) (hx : aux_sym_7121 γ x ρ) (hz : aux_sym_7121 γ z σ) (D : ℕ) (k : ℤ) :
    x ^ D = z ^ k ↔ D * ρ = k * σ := by
  obtain ⟨d, a, d0, e1, e2⟩ := hx
  obtain ⟨d', a', h_step_42966, f1, f2⟩ := hz
  have p1 : (x ^ D) ^ (d * d') = γ ^ (a * (D * d' : ℕ)) := by
    rw [_root_.zpow_mul, ← e2, _root_.zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
  have p2 : (z ^ k) ^ (d * d') = γ ^ (a' * (k * d)) := by
    rw [_root_.zpow_mul, ← f2, ← _root_.zpow_natCast (z ^ k), ← _root_.zpow_natCast z, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [← pow_left_inj₀ zero_le zero_le (mul_pos d0 h_step_42966).ne', p1, p2, (zpow_right_injective₀ h0 h1).eq_iff,
    ← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← e1, ← f1, ← mul_right_inj' (show (d : ℚ) * d' ≠ 0 by positivity) (b := D * ρ)]
  constructor <;> intro h <;> linear_combination h
theorem aux_lem_25704 (h0 : 0 < γ) {E : ℕ} (h : aux_sym_7121 γ (γ ^ E * x) ρ) : aux_sym_7121 γ x (ρ - E) := by
  obtain ⟨d, a, d0, e1, e2⟩ := h
  refine ⟨d, a - (E * d : ℕ), d0, by push_cast; linear_combination e1, ?_⟩
  rw [zpow_sub₀ h0.ne', ← e2, mul_pow, ← pow_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]
end
theorem of_complex_lem_586 {s : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} (o : aux_sym_83 s y u₀ O) {f w : ℂ → ℂ} (hw : aux_sym_9484 s y w)
    (aux_sym_7481 : complexTendstoNhdsDef_5 w 1) (h : aux_sym_9484 s y f) {ρ : ℚ} (h0 : 0 ≤ ρ) (a : complexTendstoNhdsDef_5 f ρ) : aux_sym_7121 (O.valuation (w u₀)) (O.valuation (f u₀)) ρ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have e : (ρ.den : ℚ) * ρ = k * 1 := by rw [Rat.den_mul_eq_num, hk]; simp
  refine ⟨ρ.den, k, ρ.pos, by simpa using e, ?_⟩
  rw [zpow_natCast, ← map_pow, ← map_pow]
  exact le_antisymm ((o.2.2 _ _ _ _ (aux_lem_11374 h _) (aux_lem_11374 hw _) (aux_lem_30787 a _) (aux_lem_30787 aux_sym_7481 _)).2 e.ge)
    ((o.2.2 _ _ _ _ (aux_lem_11374 hw _) (aux_lem_11374 h _) (aux_lem_30787 aux_sym_7481 _) (aux_lem_30787 a _)).2 e.le)
theorem of_complex_lem_452 {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {E : ℕ} {ρ : ℚ} (h : complexTendstoNhdsDef_5 (fun u => (s * ex u) ^ E * f u) ρ) :
    complexTendstoNhdsDef_5 f (ρ - E) := by
  obtain ⟨c, c0, h⟩ := h
  have s0 : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hs.ne')
  refine ⟨c / s ^ E, div_ne_zero c0 s0, (h.div_const _).congr fun u => ?_⟩
  have e : ex (ρ * u) = ex u ^ E * ex ((ρ - E : ℚ) * u) := by
    rw [AuxNs2418.aux_lem_4512, ← AuxNs2418.aux_lem_32162]; congr 1; push_cast; ring
  have a := pow_ne_zero E (AuxNs2418.aux_ne_zero_lem_866 u)
  have b := AuxNs2418.aux_ne_zero_lem_866 ((ρ - E : ℚ) * u)
  beta_reduce
  rw [e, mul_pow]
  generalize ex ((ρ - E : ℚ) * u) = B at b
  generalize ex u ^ E = A at a
  generalize (s : ℂ) ^ E = C at s0
  field_simp
end aux_sym_2832.aux_sym_7288.aux_sym_2249
