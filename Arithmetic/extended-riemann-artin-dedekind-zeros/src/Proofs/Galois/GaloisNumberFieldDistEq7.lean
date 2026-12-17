module

public import Proofs.Galois.GaloisNumberFieldDist15
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem aux_sym_925 (t : ℝ≥0) (x : h.W.M.F) : S.aux_sym_27 (t • x) = t • S.aux_sym_27 x := S.res.eq_of_nnreal_lem_449 t x

theorem aux_lem_22442 (x : h.W.M.F) : aux_sym_2804 (S.aux_sym_27 x) = aux_sym_2804 x := (S.res.aux_eq_lem_3563 x).2

theorem dist_le_lem_64 (x x' : h.W.M.F) : dist (S.aux_sym_27 x) (S.aux_sym_27 x') ≤ dist x x' := S.res.dist_le_lem_162 x x'

theorem dist_le_lem_87 (x x' : h.W.M.F) :
    dist (S.aux_sym_27 (x ⊞₂ x')) (S.aux_sym_27 x ⊞₂ S.aux_sym_27 x') ^ 2 ≤ 2 * (aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 x') - aux_sym_6129 x x') := by
  have := dist_le_lem_94 S.res x x'
  rwa [aux_sym_6440.aux_eq_lem_6867 (aux_sym_3844.aux_sym_10508.trans S.res.fld_2877), aux_sym_6440.aux_eq_lem_6867 (aux_sym_3844.aux_sym_10508.trans h.W.mass),
    (S.res.aux_eq_lem_3563 x).1, (S.res.aux_eq_lem_3563 x').1, sub_sub_sub_cancel_right] at this

theorem aux_le_lem_1798 (x y : h.W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have := dist_lem_19 x y 0 0
  rwa [aux_sym_4274] at this

theorem aux_eq_lem_11373 {v : S.R.F} {g : auxDef_4947} (aux_sym_6589 : g • v = v) (x : h.W.M.F) :
    aux_sym_6129 v (S.aux_sym_27 (g • x)) = aux_sym_6129 v (S.aux_sym_27 x) := by
  rw [aux_lem_5077 S, ← aux_sym_5245 g v (S.aux_sym_27 x), aux_sym_6589]

theorem aux_le_lem_2714 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : aux_sym_4202 aux_sym_247) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_step_241 : (y, u) ∈ 𝒢) (h_step_18367 : AuxNs3846 y) {I I' : Finset aux_sym_247} (hd : Disjoint I I') (h_step_13914 : AuxNs6681 I y)
    (h_step_39669 : AuxNs6681 I' z) (v : S.R.F) (h_step_39728 : AuxNs6681 I' v) (hz : z.aux_sym_181 = 0)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (h_step_4520 : 2 * N * (aux_sym_2804 y + aux_sym_2804 z) ≤ ρ)
    (h_step_9160 : aux_sym_7723 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_step_10338 : aux_sym_7723 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    aux_sym_6129 (S.aux_sym_27 (y ⊞₂ z)) v ≤ aux_sym_6129 (S.aux_sym_27 z) v + aux_sym_2804 v * (aux_sym_2804 y / √N + 4 * N * √(N * γ)) := by
  haveI := h.toExt.aux_lem_6289
  obtain ⟨F⟩ := aux_lem_31689 hd h_step_13914
  set o := γ / (4 * N * ρ) with h_step_46936
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ aux_sym_2804 y := dist_nonneg
  have h_step_18726 : 0 ≤ aux_sym_2804 z := dist_nonneg
  have aux_sym_10642 : 0 ≤ aux_sym_2804 v := dist_nonneg
  have hρ : 0 ≤ ρ := le_trans (by positivity) h_step_4520
  have ho : 0 ≤ o := by positivity
  have h_step_21009 : ρ * o ≤ γ / 4 := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · rw [h_step_46936, show ρ * (γ / (4 * N * ρ)) = γ / (4 * N) by field_simp [hpos.ne'] <;> ring]
      exact div_le_div_of_nonneg_left hγ (by norm_num) (by linarith)
  have h_step_42386 : N * aux_sym_2804 y ≤ ρ / 2 := by nlinarith [mul_nonneg aux_sym_6804.le h_step_18726]
  have hzρ : N * aux_sym_2804 z ≤ ρ / 2 := by nlinarith [mul_nonneg aux_sym_6804.le hy0]
  have h_step_40194 : aux_sym_270 h.toExt ρ z := ⟨hz, by nlinarith [mul_le_mul_of_nonneg_right hN1 h_step_18726]⟩
  have hr : ρ / (2 * N) ≤ ρ := div_le_self hρ (by linarith)
  have h_step_32934 : aux_sym_7723 h.toExt ρ o z := by
    obtain ⟨z₀, h1, h2⟩ := h_step_10338
    exact ⟨z₀, h1.mono hr, h2⟩
  have h_step_43576 : ∀ n : ℕ, aux_sym_2804 (F.P n) ≤ n * aux_sym_2804 y := by
    intro n
    induction n with
    | zero => simp [AuxNs1531.aux_eq_zero_lem_1251, aux_sym_2804]
    | succ n ih =>
      rw [AuxNs1531.aux_eq_lem_16523]
      calc aux_sym_2804 (F.P n ⊞₂ F.c n) ≤ aux_sym_2804 (F.P n) + aux_sym_2804 (F.c n) := aux_le_lem_1798 _ _
        _ ≤ n * aux_sym_2804 y + aux_sym_2804 y := by rw [F.aux_sym_5888]; linarith
        _ = ((n + 1 : ℕ) : ℝ) * aux_sym_2804 y := by push_cast; ring
  have h_step_47938 : ∀ (n : ℕ) (t : ℝ≥0), (F.P n ⊞₂ t • z).aux_sym_181 = 0 := by
    intro n t
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, (F.aux_sym_6999 h_step_18367 n).1.aux_sym_181, hz]; simp
  have h_step_41736 : ∀ (n : ℕ) (t : ℝ≥0), n ≤ N → (t : ℝ) ≤ N → aux_sym_270 h.toExt ρ (F.P n ⊞₂ t • z) := by
    intro n t hn ht
    refine ⟨h_step_47938 n t, ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc aux_sym_2804 (F.P n ⊞₂ t • z) ≤ aux_sym_2804 (F.P n) + aux_sym_2804 (t • z) := aux_le_lem_1798 _ _
      _ ≤ n * aux_sym_2804 y + t * aux_sym_2804 z := by rw [aux_eq_lem_14871]; linarith [h_step_43576 n]
      _ ≤ N * aux_sym_2804 y + N * aux_sym_2804 z := by
          nlinarith [mul_le_mul_of_nonneg_right hnN hy0, mul_le_mul_of_nonneg_right ht h_step_18726]
      _ ≤ ρ := by linarith
  have h_step_2382 : ∀ n : ℕ, n ≤ N → ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      aux_sym_6129 (S.aux_sym_27 (F.P n ⊞₂ t • z)) (S.aux_sym_27 z) ≤ t * aux_sym_2804 z ^ 2 + n * (γ + 3 * ρ * o) := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      rw [AuxNs1531.aux_eq_zero_lem_1251, aux_eq_lem_3065, aux_sym_925, aux_sym_1725, aux_sym_2604, aux_lem_22442]
      simp
    | succ n ih =>
      intro hn t ht
      rw [F.peel h_step_18367 h_step_39669 n t]
      have hap : AuxNs2807 h.toExt {F.c n} {F.P n ⊞₂ t • z, z} := by
        refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.aux_lem_21013 n).symm, F.off n⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.aux_sym_1635 n
        · rw [one_smul]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact F.of_nnreal_lem_456 h_step_18367 h_step_39669 n t
          · rw [Set.mem_singleton_iff] at hx; subst hx; exact h_step_39669.mono Finset.subset_union_right
      have := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_step_241) (F.P n ⊞₂ t • z) z
        (h_step_41736 n t (by omega) ht) h_step_40194 hap o ho h_step_32934
      have := ih (by omega) t ht
      push_cast
      linarith
  set ε := 2 * γ + 9 * (ρ * o) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_step_7688 : ∀ n : ℕ, 1 ≤ n → n < N →
      aux_sym_6129 (S.aux_sym_27 (F.s z n)) (S.aux_sym_27 (F.a z n)) ≤ n * (aux_sym_2804 z ^ 2 + ε) := by
    intro n hn1 hnN
    have aux_sym_1930 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set m := ((n : ℝ≥0)⁻¹) • F.s z n with hm
    have h_step_50624 : aux_sym_270 h.toExt ρ m := by
      refine ⟨?_, ?_⟩
      · rw [hm, aux_sym_6440.aux_sym_1080]; unfold AuxNs1531.s; rw [h_step_47938]; simp
      · rw [hm, aux_eq_lem_14871]
        unfold AuxNs1531.s
        calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * aux_sym_2804 (F.P n ⊞₂ (n : ℝ≥0) • z)
            ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * aux_sym_2804 y + n * aux_sym_2804 z) := by
              gcongr
              calc _ ≤ aux_sym_2804 (F.P n) + aux_sym_2804 ((n : ℝ≥0) • z) := aux_le_lem_1798 _ _
                _ ≤ _ := by rw [aux_eq_lem_14871]; push_cast; linarith [h_step_43576 n]
          _ = aux_sym_2804 y + aux_sym_2804 z := by
              push_cast; rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
          _ ≤ ρ := by nlinarith
    have h_step_16663 : aux_sym_7723 h.toExt ρ (2 * o) m := by
      obtain ⟨m₀, h1, h2⟩ := F.nnreal_lem_32 h_step_9160 h_step_10338 hn1
      refine ⟨m₀, h1.mono ?_, h2⟩
      rw [show 2 * (ρ / (2 * N)) = ρ / N by field_simp <;> ring]
      exact div_le_self hρ hN1
    have hap : AuxNs2807 h.toExt {F.c n} {z, m} := by
      refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.aux_lem_21013 n).symm, F.off n⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.aux_sym_1635 n
      · rw [one_smul]
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact h_step_39669.mono Finset.subset_union_right
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact (of_finset_lem_31 _).1.smul _ _ (F.of_nnreal_lem_456 h_step_18367 h_step_39669 n n)
    have h1 := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_step_241) z m h_step_40194 h_step_50624 hap (2 * o) (by positivity) h_step_16663
    have h2 := h_step_2382 n hnN.le n (by exact_mod_cast hnN.le)
    rw [hm, aux_sym_925, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_876 (S.aux_sym_27 z)] at h1
    change aux_sym_6129 (S.aux_sym_27 (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.aux_sym_27 z) ≤ _ at h2
    unfold AuxNs1531.a AuxNs1531.s
    rw [aux_sym_876]
    have e : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [e] at h1
    unfold AuxNs1531.s at h1
    push_cast at h2
    have h3 : (n : ℝ)⁻¹ * aux_sym_6129 (S.aux_sym_27 (F.c n ⊞₂ z)) (S.aux_sym_27 (F.P n ⊞₂ (n : ℝ≥0) • z)) ≤ aux_sym_2804 z ^ 2 + ε := by
      have : (n : ℝ)⁻¹ * aux_sym_6129 (S.aux_sym_27 (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.aux_sym_27 z) ≤ aux_sym_2804 z ^ 2 + (γ + 3 * ρ * o) := by
        calc _ ≤ (n : ℝ)⁻¹ * (n * aux_sym_2804 z ^ 2 + n * (γ + 3 * ρ * o)) := by gcongr
          _ = _ := by rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne',    one_mul]
      rw [hε]; linarith
    calc aux_sym_6129 (S.aux_sym_27 (F.c n ⊞₂ z)) (S.aux_sym_27 (F.P n ⊞₂ (n : ℝ≥0) • z))
        = n * ((n : ℝ)⁻¹ * aux_sym_6129 (S.aux_sym_27 (F.c n ⊞₂ z)) (S.aux_sym_27 (F.P n ⊞₂ (n : ℝ≥0) • z))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
      _ ≤ n * (aux_sym_2804 z ^ 2 + ε) := by gcongr
  set aux_sym_1305 := aux_sym_6129 v (S.aux_sym_27 (y ⊞₂ z)) with aux_sym_706
  have aux_sym_8343 : ∀ n : ℕ, aux_sym_6129 v (S.aux_sym_27 (F.a z n)) = aux_sym_1305 := by
    intro n
    rw [F.aux_eq_lem_1785 h_step_39669 n, aux_eq_lem_11373 S (F.aux_sym_35 h_step_39728 n)]
  set κ := aux_sym_2804 v * √(ε / 2) with hκ
  have h_step_18868 : 0 ≤ κ := by positivity
  have aux_sym_9897 : ∀ (q : ℝ≥0) (x : h.W.M.F), aux_sym_6129 v (S.aux_sym_27 (q • x)) = q * aux_sym_6129 v (S.aux_sym_27 x) := by
    intro q x
    rw [aux_sym_925, eq_of_nnreal_lem_359]
  have aux_sym_5024 : ∀ n : ℕ, 1 ≤ n → n < N →
      aux_sym_6129 v (S.aux_sym_27 (F.s z n)) + aux_sym_1305 - (n + 1) * κ ≤ aux_sym_6129 v (S.aux_sym_27 (F.s z (n + 1))) := by
    intro n hn1 hnN
    set q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹ with hq
    have hqv : (q : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hq]; push_cast; ring
    have aux_sym_1386 : (q : ℝ) * (n + 1) = 1 := by rw [hqv]; field_simp
    have aux_sym_2439 : 0 ≤ (q : ℝ) := q.2
    have h_step_29335 : (q : ℝ) * q * n ≤ 1 / 4 := by
      have e : (q : ℝ) * q * n = n / (((n : ℝ) + 1) ^ 2) := by rw [hqv]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsplit : q • F.s z (n + 1) = q • F.s z n ⊞₂ q • F.a z n := by
      rw [F.aux_eq_lem_8958 h_step_18367 h_step_39669 n, aux_sym_7451]
    have hD : dist (S.aux_sym_27 (q • F.s z n ⊞₂ q • F.a z n)) (S.aux_sym_27 (q • F.s z n) ⊞₂ S.aux_sym_27 (q • F.a z n)) ≤
        √(ε / 2) := by
      have h1 := dist_le_lem_87 S (q • F.s z n) (q • F.a z n)
      rw [aux_sym_925, aux_sym_925, aux_sym_3973, aux_sym_3973, F.aux_eq_lem_1850 h_step_18367 h_step_39669 n] at h1
      have h2 := h_step_7688 n hn1 hnN
      rw [aux_sym_925 S q (F.s z n), aux_sym_925 S q (F.a z n)]
      have h3 : dist (S.aux_sym_27 (q • F.s z n ⊞₂ q • F.a z n)) (q • S.aux_sym_27 (F.s z n) ⊞₂ q • S.aux_sym_27 (F.a z n)) ^ 2 ≤
          ε / 2 := by
        calc _ ≤ 2 * (q * q * aux_sym_6129 (S.aux_sym_27 (F.s z n)) (S.aux_sym_27 (F.a z n)) - q * q * (n * aux_sym_2804 z ^ 2)) := h1
          _ ≤ 2 * (q * q * (n * (aux_sym_2804 z ^ 2 + ε)) - q * q * (n * aux_sym_2804 z ^ 2)) := by gcongr
          _ = 2 * ((q : ℝ) * q * n) * ε := by ring
          _ ≤ 2 * (1 / 4) * ε := by gcongr
          _ = ε / 2 := by ring
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hA : aux_sym_6129 v (S.aux_sym_27 (q • F.s z n) ⊞₂ S.aux_sym_27 (q • F.a z n)) - κ ≤ aux_sym_6129 v (S.aux_sym_27 (q • F.s z (n + 1))) := by
      rw [hsplit]
      have h1 := abs_le.1 (aux_le_lem_3977 v (S.aux_sym_27 (q • F.s z n ⊞₂ q • F.a z n))
        (S.aux_sym_27 (q • F.s z n) ⊞₂ S.aux_sym_27 (q • F.a z n)))
      have h2 : aux_sym_2804 v * dist (S.aux_sym_27 (q • F.s z n ⊞₂ q • F.a z n)) (S.aux_sym_27 (q • F.s z n) ⊞₂ S.aux_sym_27 (q • F.a z n)) ≤ κ :=
        mul_le_mul_of_nonneg_left hD aux_sym_10642
      linarith [h1.1]
    have hB := aux_lem_27896 v (S.aux_sym_27 (q • F.s z n)) (S.aux_sym_27 (q • F.a z n))
    rw [aux_sym_9897, aux_sym_9897, aux_sym_8343] at hB
    rw [aux_sym_9897] at hA
    have H : (q : ℝ) * aux_sym_6129 v (S.aux_sym_27 (F.s z n)) + q * aux_sym_1305 - κ ≤ q * aux_sym_6129 v (S.aux_sym_27 (F.s z (n + 1))) := by linarith
    have H2 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have e1 : ((n : ℝ) + 1) * (q * aux_sym_6129 v (S.aux_sym_27 (F.s z (n + 1)))) = aux_sym_6129 v (S.aux_sym_27 (F.s z (n + 1))) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) + 1), aux_sym_1386, one_mul]
    have e2 : ((n : ℝ) + 1) * (q * aux_sym_6129 v (S.aux_sym_27 (F.s z n)) + q * aux_sym_1305 - κ) =
        aux_sym_6129 v (S.aux_sym_27 (F.s z n)) + aux_sym_1305 - (n + 1) * κ := by
      linear_combination (aux_sym_6129 v (S.aux_sym_27 (F.s z n)) + aux_sym_1305) * aux_sym_1386
    linarith
  have h_step_47766 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n : ℝ) * aux_sym_1305 - (n : ℝ) ^ 2 * κ ≤ aux_sym_6129 v (S.aux_sym_27 (F.s z n)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [F.aux_sym_1362 z, aux_sym_8343]; push_cast; linarith
    | succ n hn1 ih =>
      intro hn
      have h1 := aux_sym_5024 n hn1 (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ n * κ := mul_nonneg (Nat.cast_nonneg n) h_step_18868
      push_cast
      nlinarith
  have h_step_53245 := h_step_47766 N hN le_rfl
  have h_step_45803 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_step_42370 : (N : ℝ) ≠ 0 := aux_sym_6804.ne'
  set aux_sym_1412 := ((N : ℝ≥0)⁻¹) • F.s z N with hmN
  have h_step_46842 : ((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ h_step_45803, one_smul]
  have hdist : dist aux_sym_1412 z ≤ aux_sym_2804 y / √N := le_of_eq <| by
    have e := F.dist_nnreal_eq_lem_7 h_step_18367 h_step_39669 N
    have e2 : dist (F.s z N) ((N : ℝ≥0) • z) = √N * aux_sym_2804 y := by
      rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hy0]
    calc dist aux_sym_1412 z = dist (((N : ℝ≥0)⁻¹) • F.s z N) (((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z)) := by rw [h_step_46842]
      _ = (N : ℝ)⁻¹ * (√N * aux_sym_2804 y) := by rw [aux_sym_10020.dist_eq_of_nnreal_lem, e2]; simp
      _ = √N / N * aux_sym_2804 y := by ring
      _ = aux_sym_2804 y / √N := by rw [Real.sqrt_div_self']; ring
  have aux_sym_10764 : aux_sym_6129 v (S.aux_sym_27 aux_sym_1412) ≤ aux_sym_6129 v (S.aux_sym_27 z) + aux_sym_2804 v * (aux_sym_2804 y / √N) := by
    have h1 := dist_le_lem_5 v (S.aux_sym_27 aux_sym_1412) (S.aux_sym_27 z)
    have h2 : aux_sym_2804 v * dist (S.aux_sym_27 aux_sym_1412) (S.aux_sym_27 z) ≤ aux_sym_2804 v * (aux_sym_2804 y / √N) :=
      mul_le_mul_of_nonneg_left ((dist_le_lem_64 S aux_sym_1412 z).trans hdist) aux_sym_10642
    linarith
  have aux_sym_8976 : aux_sym_1305 - N * κ ≤ aux_sym_6129 v (S.aux_sym_27 aux_sym_1412) := by
    rw [hmN, aux_sym_9897]
    have e : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N : ℝ)⁻¹ := by simp
    rw [e]
    calc aux_sym_1305 - N * κ = (N : ℝ)⁻¹ * (N * aux_sym_1305 - N ^ 2 * κ) := by field_simp <;> ring
      _ ≤ (N : ℝ)⁻¹ * aux_sym_6129 v (S.aux_sym_27 (F.s z N)) := by gcongr
  have h_step_12081 : N * κ ≤ aux_sym_2804 v * (4 * N * √(N * γ)) := by
    have hs : √(ε / 2) ≤ 4 * √(N * γ) := by
      have h1 : ε / 2 ≤ 16 * (N * γ) := by rw [hε]; nlinarith
      calc √(ε / 2) ≤ √(16 * (N * γ)) := Real.sqrt_le_sqrt h1
        _ = 4 * √(N * γ) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hκ]
    calc (N : ℝ) * (aux_sym_2804 v * √(ε / 2)) ≤ N * (aux_sym_2804 v * (4 * √(N * γ))) := by gcongr
      _ = aux_sym_2804 v * (4 * N * √(N * γ)) := by ring
  rw [aux_sym_876, aux_sym_876 (S.aux_sym_27 z)]
  linarith

end aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95
