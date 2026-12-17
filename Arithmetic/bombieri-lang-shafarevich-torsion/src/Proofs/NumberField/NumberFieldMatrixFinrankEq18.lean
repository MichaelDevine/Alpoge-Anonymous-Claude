import Proofs.NumberField.NumberFieldFinrankLinearMap
import Proofs.NumberField.NumberFieldMatrixFinrankLe5
import Proofs.Matrix.MatrixLinearMapRingHomMem
import Proofs.Prime.PrimeCoprimeEq
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.NumberFieldMatrixNs4
open AuxNs1944 AuxNs372 AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Module Matrix
variable {K M : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g l h : ℕ}

theorem aux_sym_9569 (hε : ∀ t, e (ε t) = ex t) (t : ℚ) (n : ℕ) : ε (n * t) = ε t ^ n := e.injective (by
  rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring)

theorem aux_sym_4696 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : AuxNs372.dim A = g) {n : ℕ} (n0 : n ≠ 0) : ∃ (k : AuxStruct297) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * (16 * n)) ∧ (∀ γ : AuxNs181 k, aux_sym_4240.aux_sym_7528.aux_sym_4831 A ε (AuxNs1944.aux_sym_81 le γ)) ∧ ε (1 / n) ∈ k ∧
      ∀ γ : AuxNs181 K, (∀ P : AuxNs372.AuxStruct92 A, 8 • P = 0 → γ • P = P) → (∀ ζ : aux_sym_4014, ζ ^ (16 * n) = 1 → γ.1 ζ = ζ) → ∀ y ∈ k, γ.1 y = y := by
  have n1 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have one : ε (1 / (8 * n)) ^ (16 * n) = 1 := by
    rw [← aux_sym_9569 hε, show ((16 * n : ℕ) : ℚ) * (1 / (8 * n)) = 2 by push_cast; field_simp; norm_num]
    refine e.injective ?_
    rw [hε, map_one, ex, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, h_step_46062⟩ := AuxNs5712.number_field_finrank_le_lem_18 (K := K) (mul_ne_zero (by norm_num) n0) one
  have h_step_21241 : 8 ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A h_step_21241
  obtain ⟨K₂, i, le₂, aux_sym_5474, h_step_37264⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le₁)) fin (d ▸ (aux_sym_1701.aux_sym_199 _ A _ h_step_21241).2.le)
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  have aux_sym_9427 : ε (1 / 8) ∈ K₂ := by
    rw [show (1 / 8 : ℚ) = n * (1 / (8 * n)) by field_simp, aux_sym_9569 hε]
    exact pow_mem (le₂ hζ) n
  have aux_sym_6281 : ε (1 / n) ∈ K₂ := by
    rw [show (1 / n : ℚ) = (8 : ℕ) * (1 / (8 * n)) by push_cast; field_simp, aux_sym_9569 hε]
    exact pow_mem (le₂ hζ) 8
  exact ⟨K₂, i, le₁.trans le₂, aux_sym_5474.trans (Nat.mul_le_mul_left _ aux_sym_3360), fun γ => ⟨(h_step_37264 (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2, γ.2 _ aux_sym_9427⟩, aux_sym_6281,
    fun γ a b => (h_step_37264 ⟨γ.1, h_step_46062 γ (b _ one)⟩).2 a⟩

theorem aux_sym_5807 {X : _root_.aux_sym_4240.Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin g)} (z : aux_sym_3254 X π W φ l) {k : AuxStruct297} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : AuxNs181 k) a, ∃ a', (∀ i, AuxNs1944.aux_sym_81 le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ aux_sym_1701.AuxStruct291 _ → a' ∈ aux_sym_1701.AuxStruct291 _)) {N : ℕ} (aux_sym_3759 : N ≠ 0) :
    ∃ (k' : AuxStruct297) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (N ^ (2 * h)).factorial * finrank ℚ k ∧
      (∀ (γ : AuxNs181 k') a a', N • a ∈ aux_sym_1701.AuxStruct291 _ → (∀ i, AuxNs1944.aux_sym_81 (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ aux_sym_1701.AuxStruct291 _) ∧
      ∀ (γ : AuxNs181 k) (p : ℕ), p.Prime → ¬ p ∣ N → (∀ (n : ℕ) (P : AuxNs372.AuxStruct92 A), ¬ p ∣ n → n • P = 0 → AuxNs1944.aux_sym_81 le γ • P = P) → ∀ y ∈ k', γ.1 y = y := by
  obtain ⟨w, hw⟩ := AuxNs885.aux_sym_47 ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (Fin 8 → AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (aux_sym_1701.AuxStruct291 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A (mul_ne_zero z.iso.ne aux_sym_3759)
  have kill : ∀ a, N • a ∈ aux_sym_1701.AuxStruct291 _ → ∀ i, (l * N) • π (φ i a) = 0 := fun a m i => by
    have := z.up _ m i
    rwa [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
  obtain ⟨S, hS⟩ := aux_sym_2639.finset_eq_lem_165 (X := A) (s := {P | (l * N) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem w (aux_eq_zero_lem_1411 aux_sym_3759).1 (aux_eq_zero_lem_1411 aux_sym_3759).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hw γ a a (funext fun i => hS (AuxNs1944.aux_sym_81 le γ) f (π (φ i a)) (kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_, fun γ p hp n f => (fx γ).2 fun y o => ?_⟩
  · exact (hw (AuxNs1944.aux_sym_81 le' γ) a a' (funext q)).symm.trans ((fx (AuxNs1944.aux_sym_81 le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (N • a)).2 m))
  · obtain ⟨r, l', d, q⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p hp.ne_one
    obtain ⟨t, ht⟩ := PrimeCoprimeNs2.aux_sym_1175 hp n r o
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have u : w γ (p ^ r • (a : aux_sym_9092 (Fin h) ⧸ aux_sym_1701.AuxStruct291 (Fin h))) = p ^ r • (a : aux_sym_9092 (Fin h) ⧸ aux_sym_1701.AuxStruct291 (Fin h)) := hw γ (p ^ r • a) (p ^ r • a) (funext fun i =>
      f (l' * N) (π (φ i (p ^ r • a))) (fun v => ((Nat.Prime.dvd_mul hp).1 v).elim d n) (by
        rw [map_nsmul, map_nsmul, ← mul_smul, show l' * N * p ^ r = l * N by rw [q]; ring]
        exact kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))
    exact (congrArg (w γ) ht).symm.trans ((map_zsmul (w γ) t _).trans ((congrArg (t • ·) u).trans ht))

theorem aux_sym_9136 {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r m : ℕ} {E : ℚ → k} {θ : aux_sym_9092 n → k} (T : AuxNs5024 r E θ) (m0 : m ≠ 0) {U : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n}
    (f : ∀ a, (32 * m ^ 2) • a ∈ aux_sym_1701.AuxStruct291 n → U a - a ∈ aux_sym_1701.AuxStruct291 n) (b : aux_sym_6119 n m) : θ (U (aux_sym_9366 b)) = θ (aux_sym_9366 b) := by
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨a, ha⟩ : ∃ a : aux_sym_9092 n, 2 • m • a = aux_sym_9366 b := ⟨(2 * m : ℚ)⁻¹ • aux_sym_9366 b, by
    rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, Nat.cast_two, mul_inv_cancel₀ (mul_ne_zero two_ne_zero m1), one_smul]⟩
  have pm := MvpolyMatrixNs52.aux_mem_lem_1292 m0 b
  have lm := f a (by
    rw [show 32 * m ^ 2 = 16 * (m * (2 * m)) by ring, mul_smul, mul_smul, mul_smul, ha]
    exact nsmul_mem pm 16)
  obtain ⟨z, hz⟩ := MvpolyMatrixNs52.aux_lem_12502 (MvpolyMatrixNs52.aux_sym_208.1 (nsmul_mem lm m)).1 (MvpolyMatrixNs52.aux_sym_208.1 (nsmul_mem lm m)).2
  obtain ⟨y, hy⟩ := MvpolyMatrixNs52.aux_lem_21247 pm lm
  have q : U (aux_sym_9366 b) = aux_sym_9366 b + 2 • m • (U a - a) := by rw [smul_sub, smul_sub, ha, ← map_nsmul, ← map_nsmul, ha, add_sub_cancel]
  have s : aux_sym_4960 (aux_sym_9366 b) (m • (U a - a)) = y := by
    rw [← hy]
    simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_nsmul, LinearMap.smul_apply]
  rw [q, T.aux_sym_5201 _ _ (nsmul_mem (nsmul_mem lm m) 2), AuxNs5570.ev T (t := 0) (2 * z + y) ?_, MvpolyMatrixNs4.aux_sym_3256 T, one_mul]
  generalize m • (U a - a) = v at hz s
  simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_nsmul, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul] at s ⊢
  push_cast
  linear_combination 4 * hz + 2 * s
end aux_sym_3085.P.NumberFieldMatrixNs4

open AuxNs1944 Module aux_sym_1701 in
theorem aux_sym_3085.P.aux_sym_3791 (t : aux_sym_3085.auxDef_8356) (aux_sym_1346 : aux_sym_3085.auxDef_3961) (aux_sym_8675 : aux_sym_3085.aux_sym_4394) (sh : aux_sym_5167.aux_sym_6953.Dual.AuxNs1558) : aux_sym_3085.algHomPrimeDef_4 := by
  intro K _ A m c
  have e : aux_sym_3085.Q →+* ℂ := (IsAlgClosed.lift : aux_sym_3085.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := aux_sym_1346 K A m c e
  obtain ⟨M, i, X, π, rfl, b, aux_sym_5420⟩ := aux_sym_8675 K (aux_sym_3085.aux_sym_7835 A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, aux_sym_4565, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, aux_sym_5355, lw⟩ := z.aux_decl_3
  have q := (PrimeCoprimeNs2.aux_sym_7269 A.dim _ _ (t.2.1 0 A.dim) rfl).trans (t.2.2.1 0 A.dim _ le_rfl)
  have v0 : aux_sym_3085.aux_sym_326 (8 * A.dim) ≠ 0 := mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ aux_sym_3085.aux_sym_326 (8 * A.dim) → ∀ a b, ¬ p ∣ 2 ^ a * aux_sym_3085.aux_sym_326 (8 * A.dim) ^ b := fun p hp h => PrimeCoprimeNs2.aux_lem_28161 hp h
  replace q : ((32 * aux_sym_3085.aux_sym_326 (8 * A.dim) ^ 2) ^ (2 * (8 * A.dim))).factorial * ((8 ^ (2 * A.dim)).factorial * (16 * aux_sym_3085.aux_sym_326 (8 * A.dim) ^ 2)) ≤ aux_sym_3085.aux_sym_8248 1 A.dim := q
  generalize aux_sym_3085.aux_sym_326 (8 * A.dim) = v at q v0 nd ⊢
  have aux_sym_3759 : 32 * v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 v0)
  obtain ⟨k, _, le, deg, fx, aux_sym_638, aux_sym_6869⟩ := NumberFieldMatrixNs4.aux_sym_4696 hε em.tr.dim (pow_ne_zero 2 v0)
  obtain ⟨k', _, le', aux_sym_10888, fx', h_step_16094⟩ := NumberFieldMatrixNs4.aux_sym_5807 z le (fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := aux_sym_1701.AuxNs4764.aux_lem_29426 a
    obtain ⟨U, ac, hU⟩ := lw _ (aux_sym_4565 _ (fx γ)) N aux_sym_3759
    exact ⟨U a, hU a hN, ac.1 a⟩) aux_sym_3759
  have c0 : κ ≠ 0 := fun z => aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) (by norm_num) (aux_sym_152 0) (funext fun b => by rw [aux_sym_4240.aux_sym_2264.aux_eq_lem_931 aux_sym_5355, z, zero_mul]; rfl)
  have T : AuxNs5024 2 ε θ := AuxNs5024.aux_lem_51 e.injective (RingHom.id _) c0 (by simpa only [aux_sym_5355.ex, ← aux_sym_5355.aux_sym_5344] using aux_lem_20576 aux_sym_5355.sg two_ne_zero)
  have mem : ∀ b : AuxNs2092.K.aux_sym_6119 (Fin (8 * A.dim)) v, ∃ x : k', algebraMap k' aux_sym_3085.Q x = θ (aux_sym_9366 b) := fun b =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k') (θ (aux_sym_9366 b))).2 fun σ => by
      obtain ⟨U, ac, hU⟩ := lw _ (aux_sym_4565 _ (fx (aux_sym_3085.aux_sym_7594 le' σ))) _ aux_sym_3759
      exact (ac.2 _ (MvpolyMatrixNs52.up ((dvd_pow_self v two_ne_zero).mul_left 32) (MvpolyMatrixNs52.aux_mem_lem_1292 v0 b))).1.trans
        (NumberFieldMatrixNs4.aux_sym_9136 T v0 (fun a o => fx' (aux_sym_3085.aux_sym_7594 le_rfl σ) a _ o (hU a o)) b)
  choose x hx using mem
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, aux_sym_1319 := i, emb := em, aux_sym_5420 := aux_sym_5420, un := z, aux_sym_4519 := s, aux_sym_5355 := aux_sym_5355, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (aux_sym_3085.aux_sym_7594 le' σ)).1 P o, law := fun σ N aux_sym_3759 => ?_ },
    ⟨W, e.comp (algebraMap k' aux_sym_3085.Q), x, aux_sym_5355.sg, ⟨⟨_, le' aux_sym_638⟩, (hε _).trans (by push_cast; rfl)⟩, κ, c0, funext fun b => ?_⟩, rfl, rfl,
    fun γ p hp n f g => h_step_16094 ⟨γ.1, aux_sym_6869 γ (fun P => f 8 P (by simpa using nd p hp n 3 0)) fun ζ => g _ ζ (nd p hp n 4 2)⟩ p hp (nd p hp n 5 2) f⟩
  · refine aux_sym_10888.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ (16 * v ^ 2), ← mul_assoc _ (16 * v ^ 2), ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (aux_sym_4565 _ (fx (aux_sym_3085.aux_sym_7594 le' σ))) (32 * N) (mul_ne_zero (by norm_num) aux_sym_3759)
    exact ⟨U, ac, fun a o => fx' (aux_sym_3085.aux_sym_7594 le_rfl σ) a _ (MvpolyMatrixNs52.up (dvd_mul_right 32 _) o) (hU a (MvpolyMatrixNs52.up (dvd_mul_right 32 N) o)),
      fun a o => hU a (MvpolyMatrixNs52.up (dvd_mul_left N 32) o)⟩
  · have r : AuxNs2092.K.aux_sym_283 b = aux_sym_152 (aux_sym_9366 b) := by ext <;> simp [AuxNs2092.K.aux_sym_283, aux_sym_152, aux_sym_9366]
    show AuxNs2092.K.aux_sym_4578 W (AuxNs2092.K.aux_sym_283 b) = κ * e (algebraMap k' aux_sym_3085.Q (x b))
    rw [r, aux_sym_5355.aux_sym_5344, hx]
