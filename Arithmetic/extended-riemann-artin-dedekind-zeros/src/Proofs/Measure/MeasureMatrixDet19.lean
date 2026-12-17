module
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureMatrixZmod20
public import Proofs.Measure.MeasureZmodPrimeLe39
public import Proofs.Measure.MeasureMatrixDet21
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Measure.MeasureZmodLogLe5
public import Proofs.Measure.MeasureZmodPrime139
public import Proofs.ZMod.AlgHomZmodPrime3
public import Proofs.Matrix.MatrixSubmoduleLinIndepEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureMatrixNs54

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_9833.Cone aux_sym_10207.AuxNs124

def aux_sym_1053 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : aux_sym_6449 Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (v : OnePoint (ZMod P)) :
    (w.core P).W'.M.F :=
  zmodNnrealDef_14 (w.sys P h7) n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v

def zmodNnrealDef_7 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : aux_sym_6449 Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (x : OnePoint (aux_sym_7243 P)) :
    (w.A.res P).M.F :=
  (w.core P).aux_decl_62 (aux_sym_1053 w P h7 n e st σ' E (Function.invFun (aux_sym_138 (P : ℕ)) x))

theorem finset_ne_lem_5 {σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Unit Empty σ) :
    (Finset.univ : Finset σ) = {e.up (), e.lo ()} ∧ e.up () ≠ e.lo () := by
  refine ⟨?_, ?_⟩
  · ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact x.elim
  · intro h
    have := e.injective h
    simp at this

theorem zmod_of_prime_nnreal_lem {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (h : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (v : ℤ) :
    zmodNnrealDef_14 S n a c E₁ E₂ (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 p v) =
      zmodPrimeNnrealDef_6 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E₂ := by
  rw [zmod_lem_153 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem nnreal_le_of_zmod_prime_lem {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} (hW : auxDef_5356) {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : aux_sym_6449 Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, AuxNs5949 n (st α)) (aux_sym_7039 : nnrealDef_121 e st)
    {b : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (hle : ∀ α m μ, st α m μ ≤ b m μ)
    {lo hi : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    {k : ℕ} (ν : Fin k → ℤ) (hk : 3 ≤ k) (h_step_3017 : Function.Injective fun v => (ν v : ZMod p))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_step_41347 : (σ' : ℝ) ≤ lo) (h_step_16452 : 4 * hi ≤ k * σ') (s : ℤ)
    {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) :
    aux_sym_6129 (((k : ℝ≥0) * σ')⁻¹ • aux_sym_312 p (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 p ν) (fun v => zmodNnrealDef_14 S n (σ' • st (e.up ())) (σ' • st (e.lo ()))
             (fun ω => E ω (e.up ())) (fun ω => E ω (e.lo ())) v) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 p s)) (aux_sym_9505 W V) ≤
      aux_sym_6129 (aux_decl_413 S n (fun _ => b) E) (aux_sym_9505 W V) := by
  classical
  obtain ⟨huniv, aux_sym_8036⟩ := finset_ne_lem_5 e
  set a := st (e.up ()) with h_step_6211
  set c := st (e.lo ()) with h_step_12036
  set E₁ : aux_sym_1797 → ZMod (p ^ n) := fun ω => E ω (e.up ()) with h_step_20940
  set E₂ : aux_sym_1797 → ZMod (p ^ n) := fun ω => E ω (e.lo ()) with h_step_26162
  set N := aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 p ν with hN
  have h_step_39701 : AuxNs2909 (aux_sym_352 E₁ E₂) := aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_21941 (E := fun α ω => E ω α) hE aux_sym_8036
  have h_step_35146 : N.card = k := aux_sym_4249.aux_sym_1256.aux_sym_5838.card_eq_lem_126 h_step_3017
  have aux_sym_9068 : 3 ≤ N.card := h_step_35146 ▸ hk
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_41279 : (0 : ℝ) < σ' := lt_of_lt_of_le one_pos (by exact_mod_cast hσ1)
  have ha : AuxNs5949 n a := hst _
  have hc : AuxNs5949 n c := hst _
  have hac : ∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ := fun i μ _ =>
    ⟨(aux_sym_7039 () i μ).1, (aux_sym_7039 () i μ).2.1⟩
  have hd : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, σ' * a m μ = σ' * c m μ ∨
      (2 * μ / N.card ≤ ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ∧
        ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ≤ μ) := by
    intro m μ _
    obtain ⟨h1, -, h3, h4⟩ := aux_sym_7039 () m μ
    rcases h4 with h4 | h4
    · left
      change σ' * st (e.up ()) m μ = σ' * st (e.lo ()) m μ
      rw [h4]
    · right
      have hc0 : (0 : ℝ) ≤ c m μ := (c m μ).2
      have aux_sym_4153 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h3
      have hane : a m μ ≠ 0 := by
        intro h0
        have : (a m μ : ℝ) = 0 := by exact_mod_cast h0
        change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
        linarith
      obtain ⟨hlo, hhi⟩ := hsupp (e.up ()) m μ hane
      rw [h_step_35146]
      push_cast
      change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
      constructor
      · rw [div_le_iff₀ aux_sym_6142]
        nlinarith
      · nlinarith
  have aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) (fun _ : aux_sym_1797 => ()) := AuxNs325.aux_lem_29309 h_step_39701.1
  have hy : ∀ v ∈ N, aux_sym_34 (fun _ : aux_sym_1797 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => AuxNs423.aux_sym_10174 _
  have hs := aux_sym_10207.aux_sym_5838.nnreal_card_of_zmod_lem_5 S hW ha hc hac σ' aux_sym_9068 hd h_step_39701 aux_sym_5944 hy (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 p s)
  simp only [aux_sym_10020.aux_sym_4274, AuxNs5099.aux_eq_zero_lem_2115] at hs
  rw [hs, smul_smul, show ((N.card : ℝ≥0)) = (k : ℝ≥0) by rw [h_step_35146]]
  have h_step_2061 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_step_4729 : σ' ≠ 0 := by
    intro h0
    rw [h0] at hσ1
    exact absurd hσ1 (by norm_num)
  have aux_sym_9897 : ((k : ℝ≥0) * σ')⁻¹ * (k : ℝ≥0) = σ'⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ h_step_2061, one_mul]
  rw [aux_sym_9897]
  set sh := aux_sym_6004 N.card (σ' • a) (σ' • c) with h_step_45126
  have h_step_51276 : ∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, (σ' • c) i μ ≤ (σ' • a) i μ ∧ (σ' • a) (i + 1) μ ≤ (σ' • c) i μ :=
    fun i μ hμ => ⟨mul_le_mul_of_nonneg_left (hac i μ hμ).1 (by positivity), mul_le_mul_of_nonneg_left (hac i μ hμ).2 (by positivity)⟩
  obtain ⟨h_step_49142, hC'', h_step_52337⟩ := card_le_of_nnreal_lem_8 (N := N) hW (MeasurableMeasureNs101.of_nnreal_lem_244 ha σ') (MeasurableMeasureNs101.of_nnreal_lem_244 hc σ')
    h_step_51276 aux_sym_9068 hd
  set A'' : ℕ → ℝ → ℝ≥0 := fun m => aux_sym_9833.aux_sym_23 p ((σ' • a) m - sh m) with h_step_23701
  set C'' : ℕ → ℝ → ℝ≥0 := fun m => aux_sym_9833.aux_sym_23 p ((σ' • c) m + sh m) with h_step_7531
  have aux_sym_9303 : zmodNnrealDef_14 S n (σ' • a - sh) (σ' • c + sh) E₁ E₂ (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 p s) =
      zmodNnrealDef_14 S n A'' C'' E₁ E₂ (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 p s) :=
    AuxStruct209.eq_of_zmod_lem_84 S (fun i μ hμ => by simp [h_step_23701, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ])
      (fun i μ hμ => by simp [h_step_7531, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]) _
  have hX : AuxNs2909 (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) :=
    (AuxNs4970.of_zmod_lem_22 h_step_39701 (s : ZMod (p ^ n))).aux_decl_90
  rw [aux_sym_9303, zmod_of_prime_nnreal_lem S h_step_49142 hC'' (fun m μ hμ => (h_step_52337 m μ hμ).2) h_step_39701 s, aux_sym_10020.aux_sym_7451,
    ← aux_lem_17964 S h_step_49142 _ hX, ← aux_lem_17964 S hC'' _ h_step_39701.snd]
  set g : Matrix σ σ ℤ := Matrix.transvection (e.up ()) (e.lo ()) s with hg
  set b'' : σ → ℕ → ℝ → ℝ≥0 := fun α => if α = e.up () then σ'⁻¹ • A'' else σ'⁻¹ • C'' with h_step_30975
  have h_step_27897 : ∀ ω, (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.up ()) =
      E ω (e.up ()) + (s : ZMod (p ^ n)) * E ω (e.lo ()) ∧
      (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.lo ()) = E ω (e.lo ()) := by
    intro ω
    simp [hg, Matrix.mulVec, dotProduct, Matrix.transvection, huniv, Finset.sum_pair aux_sym_8036, aux_sym_8036, aux_sym_8036.symm,
      Matrix.one_apply]
  have h_step_14909 : aux_decl_413 S n b'' (fun ω => Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) =
      zmodPrimeNnrealDef_6 S n (σ'⁻¹ • A'') (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n (σ'⁻¹ • C'') E₂ := by
    rw [aux_decl_413, huniv, AuxNs2796.aux_eq_lem_14272 aux_sym_8036]
    congr 1
    · simp only [h_step_30975, ite_true]
      congr 1
      funext ω
      exact (h_step_27897 ω).1
    · simp only [h_step_30975, aux_sym_8036.symm, ite_false]
      congr 1
      funext ω
      exact (h_step_27897 ω).2
  have h_step_35695 : ∀ α, AuxNs5949 n (b'' α) := by
    intro α
    by_cases h : α = e.up ()
    · simp only [h_step_30975, h, ite_true]; exact MeasurableMeasureNs101.of_nnreal_lem_244 h_step_49142 _
    · simp only [h_step_30975, h, ite_false]; exact MeasurableMeasureNs101.of_nnreal_lem_244 hC'' _
  have h_step_26491 : ∀ (f : ℝ → ℝ≥0) μ, aux_sym_9833.aux_sym_23 p f μ ≤ f μ := fun f μ => by
    unfold aux_sym_9833.aux_sym_23
    exact Set.indicator_le_self _ _ μ
  have h_step_19439 : 0 < σ' := pos_iff_ne_zero.2 h_step_4729
  have h_step_35510 : ∀ α m μ, b'' α m μ ≤ b m μ := by
    intro α m μ
    have aux_sym_10764 : σ'⁻¹ * A'' m μ ≤ a m μ := by
      rw [inv_mul_le_iff₀ h_step_19439]
      refine (h_step_26491 _ μ).trans ?_
      exact tsub_le_self
    by_cases h : α = e.up ()
    · simp only [h_step_30975, h, ite_true, Pi.smul_apply, smul_eq_mul]
      exact aux_sym_10764.trans (hle _ m μ)
    · simp only [h_step_30975, h, ite_false, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ (hle (e.up ()) m μ)
      by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
      · exact le_trans (mul_le_mul_of_nonneg_left (h_step_52337 m μ hμ).1 (by positivity)) aux_sym_10764
      · simp [h_step_7531, aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have aux_sym_6395 : IsUnit ((g.det : ℤ) : ZMod p) := by
    rw [hg, Matrix.det_transvection_of_ne _ _ aux_sym_8036]
    simp
  rw [← h_step_14909]
  exact aux_sym_10207.AuxNs204.zmod_le_of_matrix_det_lem S h_step_35695 hb h_step_35510 g aux_sym_6395 hE hV

theorem of_zmod_prime_lem_3 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 F) {α γ : σ} (hαγ : α ≠ γ) :
    AuxNs2909 (aux_sym_352 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

theorem of_nnreal_lem_36 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem of_zmod_prime_lem_11 {p n : ℕ} [Fact p.Prime] {A B : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 A B)) : AuxNs2909 A :=
  h.comp (aux_lem_30302 (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(q, 0), rfl⟩)

theorem of_zmod_prime_lem_8 {p n : ℕ} [Fact p.Prime] {A B : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 A B)) : AuxNs2909 B :=
  h.comp (aux_lem_30302 (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(0, q), rfl⟩)

theorem aux_ne_lem_178 {σ : Type} (e : aux_sym_6449 Unit Empty σ) : e.up () ≠ e.lo () := by
  intro h
  have := e.injective h
  simp at this

theorem zmod_of_prime_nnreal_lem_3 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (h : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : ℤ) :
    zmodNnrealDef_14 S n a c E₁ E₂ (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 p v) =
      zmodPrimeNnrealDef_6 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E₂ := by
  rw [zmod_lem_153 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem aux_sym_8699 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (e : aux_sym_6449 Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, AuxNs5949 n (st α))
    (aux_sym_7039 : nnrealDef_121 e st) {k : ℕ} (ν : Fin k → ℤ)
    (σ' : ℝ≥0) (s : ℤ) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    (∀ v, zmodNnrealDef_7 w P h7 n e st σ' E (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      σ' • (w.aux_decl_194 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
        w.aux_decl_194 P n (st (e.lo ())) (E (e.lo ())))) ∧
    aux_sym_10283 (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) (zmodNnrealDef_7 w P h7 n e st σ' E)
        (((s : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      (w.core P).aux_decl_62 (aux_sym_312 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 P ν) (aux_sym_1053 w P h7 n e st σ' E) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P s)) := by
  have h_step_36968 : AuxNs2909 (aux_sym_352 (E (e.up ())) (E (e.lo ()))) := of_zmod_prime_lem_3 hE (aux_ne_lem_178 e)
  have hsa : AuxNs5949 n (σ' • st (e.up ())) := of_nnreal_lem_36 (hst _) σ'
  have aux_sym_9897 : AuxNs5949 n (σ' • st (e.lo ())) := of_nnreal_lem_36 (hst _) σ'
  have hint : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), (σ' • st (e.up ())) (m + 1) μ ≤ (σ' • st (e.lo ())) m μ :=
    fun m μ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (aux_sym_7039 () m μ).2.1 (by positivity)
  refine ⟨fun v => ?_, ?_⟩
  · have hr : (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = aux_sym_138 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P (ν v)) :=
      (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_eq_lem_10342 (ν v)).symm
    simp only [zmodNnrealDef_7]
    rw [hr, Function.leftInverse_invFun (aux_sym_138 (P : ℕ)).injective]
    simp only [aux_sym_1053]
    rw [zmod_of_prime_nnreal_lem_3 (w.sys P h7) hsa aux_sym_9897 hint h_step_36968 (ν v)]
    have hu1 : AuxNs2909 (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) :=
      of_zmod_prime_lem_11 (aux_sym_4249.aux_sym_1256.AuxNs4970.of_zmod_lem_22 h_step_36968 _)
    have hu2 : AuxNs2909 (E (e.lo ())) := of_zmod_prime_lem_8 h_step_36968
    rw [aux_lem_17964 (w.sys P h7) (hst _) σ' hu1, aux_lem_17964 (w.sys P h7) (hst _) σ' hu2, ← aux_sym_10020.aux_sym_7451,
      Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_1073]
    simp only [AuxNs1686.aux_decl_194, h7, dite_true]
  · simp only [aux_sym_4249.aux_sym_1256.aux_sym_312, Core.aux_decl_62]
    rw [← aux_eq_lem_12801]
    congr 1
    rw [aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114, Finset.map_eq_image, Finset.image_image]
    congr 1

theorem zmod_le_of_log_lem (c : ℕ) (hc : 1 ≤ c) (sc : AuxStruct286) (g : aux_sym_6503) (hR : AuxNs1240 c sc g) {k : ℕ}
    (ν : Fin k → ℤ) (hν : Function.Injective ν) (h_step_33949 : (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) {H : ℝ} (hH : 1 ≤ H)
    (h_step_39491 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)) (h_step_11153 : ∀ v, (|ν v| : ℝ) ≤ H) (s : ℤ)
    (hs : AuxNs207.auxDef_4804 ν (s, 1)) (h_step_53213 : (|s| : ℝ) ≤ H) :
    sc.ω.AuxNs6603 (1 / 8) fun P => 7 ≤ (P : ℕ) ∧ Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (s : ZMod P) ≠ (ν v : ZMod P) := by
  obtain ⟨⟨_, _⟩, _, _, h_step_49283, h_step_38957, _, _, _, _⟩ := hR
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45884 : 100 ≤ g.β * sc.T := by nlinarith
  have hlo : (7 : ℝ) ≤ sc.lo :=
    le_trans (by linarith) (le_trans (le_self_pow₀ (by linarith) hc0) h_step_38957)
  have h7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have := (sc.aux_sym_7862 P hP).1
    exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith)
  have h_step_19766 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_42454 : (k : ℝ) ≤ sc.T := h_step_33949.trans h_step_19766
  set N : Finset ℤ := Finset.univ.image ν with hN
  have hsN : s ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨v, _, aux_sym_6589⟩
    exact hs.2 v (by rw [aux_sym_6589]; ring)
  have h_step_3066 : ∀ v ∈ N, |(v : ℝ)| ≤ H := by
    intro v aux_sym_6589
    rw [hN, Finset.mem_image] at aux_sym_6589
    obtain ⟨u, _, rfl⟩ := aux_sym_6589
    exact_mod_cast h_step_11153 u
  have hM := zmod_log_lem sc.ω hH h_step_3066 hsN (by exact_mod_cast h_step_53213)
  have hcard : (N.card : ℝ) ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := ν)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_43327 : sc.T ^ 2 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he0]
    have h_step_14050 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
    calc sc.T ^ 2 * sc.e ≤ sc.T ^ 2 * (1 / sc.T) := by gcongr
      _ = sc.T := by field_simp
      _ ≤ sc.G := sc.aux_sym_10381
  have hΛ : sc.T ^ 4 ≤ sc.ω.Λ := by
    calc sc.T ^ 4 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ = (sc.T ^ 2) ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := by gcongr
      _ ≤ sc.ω.Λ := sc.fld_1990
  have h_step_24673 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hΛ
  have aux_sym_5417 : Real.log (2 * H) ≤ sc.T + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_step_46413 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤ 1 / 8 := by
    rw [div_le_iff₀ h_step_24673]
    have h1 : ((N.card : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith) 2
    have h2 : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (sc.T + 1) :=
      mul_le_mul h1 aux_sym_5417 h_step_46413 (by positivity)
    have h3 : (sc.T + 1) ^ 2 * (sc.T + 1) ≤ 8 * sc.T ^ 3 := by nlinarith
    have h4 : 64 * sc.T ^ 3 ≤ sc.T ^ 4 := by
      have : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  refine (AuxNs26.AuxNs6603.mono sc.ω hM hw fun P hP hinj => ⟨h7 P hP, fun v u hvu => ?_, fun v aux_sym_4750 => ?_⟩)
  · apply hν
    exact hinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ u))) hvu
  · have := hinj (Finset.mem_insert_self s N)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v))) aux_sym_4750
    exact hs.2 v (by rw [this]; ring)


end aux_sym_10207.MeasureMatrixNs54
