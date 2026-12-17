import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleLe
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule3
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs3213
open aux_sym_9017
section
open IntermediateField Submodule Set Filter Module MvPowerSeries aux_sym_9017.AuxNs5970
def aux_sym_6369 (n₀ c : ℕ) : Prop := auxDef_959 fun k K _ _ _ => AuxNs15 k K → AuxNs360 k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → auxDef_3098 k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ AuxNs360 F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
theorem aux_sym_3409 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8814 : aux_sym_9017.auxDef_11301) (aux_sym_10741 : aux_sym_9017.finrankSubmoduleFrequentlyDef) (aux_sym_10406 : aux_sym_9017.aux_sym_10207) (ord : aux_sym_9017.auxDef_6686) (aux_sym_10411 : aux_sym_9017.auxDef_3883) (aux_sym_3273 : aux_sym_9017.auxDef_11856) (cn : aux_sym_9017.eventuallyDef_6) (n₀ : ℕ) : aux_sym_6369 n₀ (2 ^ n₀ * (3 * n₀ * (2 * aux_sym_5702 n₀))) := by
  intro k K _ _ _ _ f aux_sym_3431 n hn aux_sym_7125 U B b i fU aux_sym_10569 aux_sym_6050 aux_sym_9892 aux_sym_3389 i0 hb
  obtain ⟨n', t, ht, e⟩ := aux_sym_4571 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans aux_sym_7125)
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (aux_sym_8814.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, h_step_2333⟩ := (ord k K aux_sym_3431 _ t D τ U ty fU).1 b hb
  obtain ⟨β, aux_sym_1920, h_step_31829⟩ := B.exists_mem_ne_zero_of_ne_bot aux_sym_6050
  have aux_sym_6170 : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_step_50721 : U ^ i * B ≠ ⊥ := mul_ne_zero aux_sym_6170 aux_sym_6050
  have aux_sym_3082 := (fU.pow i).mul aux_sym_10569
  obtain ⟨j, aux_sym_3336, a, ha, cp, hs⟩ := (ord k K aux_sym_3431 _ t D τ _ ty aux_sym_3082).2.2 (b * i) (Nat.mul_pos aux_sym_3389 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, aux_lem_12812 (aux_lem_21709 ms i) (aux_mem_lem_2103 aux_sym_1920),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_step_31829 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right h_step_2333 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos aux_sym_3389 i0) aux_sym_3336).trans_le ha)
  obtain ⟨F, h_step_46425, aux_sym_10862, hF⟩ := aux_sym_10411 k K aux_sym_3431 _ t D τ _ ty (aux_sym_3082.pow j) a a0 hs
  have aux_sym_5389 : AuxNs15 k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 le_top f))
  obtain ⟨q, t', ht', e'⟩ := aux_sym_4571 aux_sym_5389
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_step_46425 (bot_unique fun x m => aux_sym_3431 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (aux_sym_7649 k F aux_sym_5389 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (aux_sym_8814.1 k F aux_sym_5389 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans aux_sym_7125).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, aux_sym_3409, l⟩ := low aux_sym_10741 aux_sym_10406 aux_sym_3273 cn f aux_sym_3431 ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (aux_sym_3082.pow j) (pow_ne_zero j h_step_50721)
    (aux_lem_25430 h_step_50721 (aux_lem_27920 aux_sym_6170 aux_sym_9892) aux_sym_3336) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_step_46425, aux_sym_10862, j * j', Nat.mul_pos aux_sym_3336 p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * aux_sym_5702 n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Filter Module aux_sym_9017.AuxNs1228
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_1292 (aux_sym_1193 : aux_sym_9017.auxDef_3595) (aux_sym_8551 : aux_sym_9017.auxDef_13503) {n c : ℕ} (hc : aux_sym_6369 n c) : ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), AuxStruct153 z D → auxDef_13048 k K → AuxNs360 F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → aux_sym_8115 F D μ → AuxStruct291 F D d μ →
      ∃ E : IntermediateField F K, AuxNs360 E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ aux_sym_8115 E D (μ + (μ + 1) * c) := by
  rintro k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ aux_sym_9054 e ⟨w, aux_sym_6643, N, aux_sym_3759, h_step_28287, B⟩ ⟨m, b, aux_sym_3389, aux_sym_9404, L⟩
  have := aux_sym_7755 k F
  have R := aux_sym_8551 k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (aux_sym_4644 D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, aux_sym_5432, aux_sym_4126, j, aux_sym_3336, M, B', l⟩ := hc F K (AuxNs15.top F f.fg) g d aux_sym_9054 e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (aux_lem_13466 ge subset_span) aux_sym_3389 i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos aux_sym_3389 i0) aux_sym_3336
    omega)
  refine ⟨E, aux_sym_4126, drop g E aux_sym_5432 e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((aux_sym_1193 k F K (aux_sym_4644 D w) N).2 B).1 M (M * N) le_rfl
    have q := ((aux_sym_1193 F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((aux_sym_1193 k F K (aux_sym_4644 D (M * w)) (M * N)).2 (aux_lem_19508 p (aux_sym_10847 _ _))).2.2 E (aux_sym_4644 D (N * (j * (i * m + i))))
      (aux_lem_19508 q (aux_lem_6570 (aux_lem_6570 ((mul_le_mul' (aux_lem_6570 le_rfl i) le_rfl).trans (aux_lem_33047 _ _)) j) N))
    exact aux_lem_19508 r ((R _).2.1 _)
theorem aux_lem_10864 (sub : aux_sym_9017.auxDef_6731) (aux_sym_1193 : aux_sym_9017.auxDef_3595) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (tow : aux_sym_9017.auxDef_1890) {n m c a : ℕ} (hc : aux_sym_6369 n c) (ha : a = 1 + 2 * c) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra aux_sym_7787 k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), AuxNs15 aux_sym_7787 k → AuxStruct153 z D → AuxNs360 k K → auxDef_13048 k K →
    AuxNs360 F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, aux_sym_8115 F D μ → AuxStruct291 F D d μ →
      ∃ l > 0, l ≤ (2 * a + 2 + ((2 * a + 2) * m * n + 1 + a)) ^ s * μ ∧ AuxNs34 k K l := by
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero
  | succ s hC =>
    intro k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f aux_sym_3824 gt g d aux_sym_4711 aux_sym_9054 e μ aux_sym_3731 B L
    obtain ⟨E, aux_sym_4126, ⟨d', aux_sym_4684, e'⟩, B'⟩ := aux_sym_1292 aux_sym_1193 aux_sym_8551 hc k F K σ z D f gt g d μ aux_sym_9054 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : aux_sym_8115 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases aux_sym_7381 sub aux_sym_1193 tow q f aux_sym_3824 gt aux_sym_4126 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_self_pow s.succ_ne_zero _))), r⟩
    · obtain ⟨l, aux_sym_7933, t, r⟩ := hC k E K σ z D q f aux_sym_3824 gt aux_sym_4126 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le aux_sym_3731 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, aux_sym_7933, t.trans (by rw [← mul_assoc, Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))), r⟩
theorem aux_sym_2745 (cp : aux_sym_4033.aux_sym_7037.computableDef_20) : ∃ a : ℕ → ℕ, Primrec a ∧ ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * AuxNs5970.aux_sym_5702 n))) := by
  have ad := fun f g a b => ((cp f g).1 a b).1
  have mu := fun f g a b => ((cp f g).1 a b).2.1
  have aux_sym_9569 := fun f g a b => ((cp f g).1 a b).2.2.1
  have k : Primrec AuxNs5970.aux_sym_5702 := mu _ _ (mu _ _ ((cp id id).1 .id .id).2.2.2 (mu _ _ (.const 2) (aux_sym_9569 _ _ (.const 3) .id)))
    (aux_sym_9569 _ _ (ad _ _ (mu _ _ (mu _ _ (.const 2) (aux_sym_9569 _ _ (.const 2) .id)) (.const 3)) (.const 1)) .id)
  exact ⟨_, ad _ _ (.const 1) (mu _ _ (.const 2) (mu _ _ (aux_sym_9569 _ _ (.const 2) .id) (mu _ _ (mu _ _ (.const 3) .id) (mu _ _ (.const 2) k)))), fun _ => rfl⟩
theorem aux_sym_3231 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8814 : aux_sym_9017.auxDef_11301) (aux_sym_10741 : aux_sym_9017.finrankSubmoduleFrequentlyDef) (aux_sym_10406 : aux_sym_9017.aux_sym_10207) (ord : aux_sym_9017.auxDef_6686) (aux_sym_10411 : aux_sym_9017.auxDef_3883) (aux_sym_3273 : aux_sym_9017.auxDef_11856) (cn : aux_sym_9017.eventuallyDef_6) (sub : aux_sym_9017.auxDef_6731) (aux_sym_1193 : aux_sym_9017.auxDef_3595) (aux_sym_8551 : aux_sym_9017.auxDef_13503)
    (tow : aux_sym_9017.auxDef_1890) (cp : aux_sym_4033.aux_sym_7037.computableDef_20) : AuxNs2186.finrankCardDef_2 := by
  obtain ⟨a, pa, ha⟩ := aux_sym_2745 cp
  have q : Primrec fun p : ℕ × ℕ => a p.1 := pa.comp .fst
  have x : Primrec fun p : ℕ × ℕ => 2 * a p.1 + 2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) q) (.const 2)
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp x (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp x .snd) .fst)) q)) (Primrec.succ.comp .fst)).to_comp, ?_⟩
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ aux_sym_8633 g gt cd μ aux_sym_3731 w b aux_sym_3389 l r
  obtain ⟨i, i0, ne, -⟩ := (aux_sym_8551 k K fg σ z D f 0).2.2.2.2.2 gt
  exact aux_lem_10864 sub aux_sym_1193 aux_sym_8551 tow (aux_sym_3409 aux_sym_7649 aux_sym_8814 aux_sym_10741 aux_sym_10406 ord aux_sym_10411 aux_sym_3273 cn n) (ha n) m0 h (n + 1) k k K σ z D aux_sym_8633 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ aux_sym_3731 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ aux_sym_3731, (aux_sym_1193 k k K _ i).1 ne⟩
    ⟨w, b, aux_sym_3389, l, by rwa [aux_sym_332, span_eq]⟩
end AuxNs2186.AuxNs3213
