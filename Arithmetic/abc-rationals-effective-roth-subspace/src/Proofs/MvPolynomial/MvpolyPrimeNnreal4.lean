import Proofs.MvPolynomial.MvpolyPrimeNnrealLe5
import Proofs.Prime.PrimeLogCardLe
import Proofs.MvPolynomial.MvpolySubmodulePrimeEq9
import Proofs.MvPolynomial.MvpolyPrimeNnrealEq
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapIff6
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe18
import Proofs.MvPolynomial.MvpolySubmodulePrimeIff3
import Proofs.Finset.NnrealFinsetCardLe13
import Proofs.MvPolynomial.MvpolyLogNnrealLe4
import Proofs.General.Nnreal24
import Proofs.MvPolynomial.MvpolyPolyAlgHomLe7
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem14
import Proofs.MvPolynomial.MvpolyExpLogLe8
import Proofs.Finset.FinsetListSum2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_5167 aux_sym_5167.aux_sym_10514 aux_sym_319
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs6095 aux_sym_5167.E
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section
variable [AuxNs32] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem aux_lem_7267 (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ auxDef_348 k s) (x : auxDef_1677 ι φ s k)
    (i : Fin s)
    (P : aux_sym_7815 (AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k))))
    (hP : P.AuxNs366 (auxDef_10325 a)) : ((finsetDef_35 κ n x i P).K (.inl ())).AuxNs366 (auxDef_10325 a) := by
  have h0 := MvpolyNnrealNs.aux_le_lem_3185 (s := s) hk
  have two : a ≤ 2 * auxDef_348 k s := by linarith
  refine (aux_sym_7815.aux_lem_4021 ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold finsetDef_76
  refine (aux_sym_7815.aux_lem_4021 ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem aux_lem_8050 (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ auxDef_348 k s)
    (x : auxDef_1677 ι φ s k) :
    ∀ j : ℕ, (auxDef_9583 κ n x j).AuxNs366 (auxDef_10325 a)
  | 0 => ha
  | j + 1 => by
    rw [MvpolyNnrealNs.aux_lt_lem_95]
    split_ifs with h
    · exact ⟨aux_lem_8050 hk ha x j, aux_lem_7267 hk ha x ⟨j, h⟩ _
          (aux_lem_8050 hk ha x j)⟩
    · exact aux_lem_8050 hk ha x j

theorem aux_lem_25234 (hk : 1 ≤ k) (he : 0 ≤ e) (aux_sym_10411 : (2 * s + 8) * e ≤ auxDef_348 k s)
    (x : auxDef_1677 ι φ s k) :
    auxDef_7664 (listDef_46 ι κ φ n s k x) (auxDef_13487 e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ auxDef_348 k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) aux_sym_10411
  obtain ⟨h₁, h₂⟩ := aux_le_lem_285 (ι := ι) (B := aux_sym_319.auxDef_4559 ι n s k) he i
  have one : (1 : ℝ) ≤ AuxNs32.sz k := by
    exact_mod_cast (show 1 ≤ AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [MvpolyNnrealNs.aux_le_lem_738 (s := s) hk]) one), two,
    aux_lem_7267 hk two x i _ (aux_lem_8050 hk two x i)⟩

theorem of_mvpoly_prime_lem_14 (span : AuxNs4345) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : aux_decl_998 ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) →
        AuxNs6835 ι κ φ s → ℤ}
    {len : aux_sym_7815 (AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k))) →
        aux_sym_7815 (AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : AuxNs32.sz k < p) (hN : (AuxNs32.sz k : ℝ) ≤ N) (aux_sym_4271 : N ^ 3 ≤ p)
    (hy : auxDef_11475 p n y' (aux_sym_2469 (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (aux_sym_10411 : (2 * s + 8) * e ≤ auxDef_348 k s)
    (aux_sym_4685 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / auxDef_348 k s) ≤ AuxNs32.sz k)
    (aux_sym_8186 : aux_decl_949 p (aux_sym_7386 ι κ φ n s) N e (AuxNs32.sz k) y' len) {x : auxDef_1677 ι φ s k}
    {dp : AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (aux_sym_4142 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (aux_sym_3898 : finsetSumDef_112 x dq)
    (hR : sumDef_221 (listDef_46 ι κ φ n s k x) (auxDef_13487 e) len dp (2 * e) (1 / (AuxNs32.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (h_step_34073 : auxDef_11193 x g τ γ) :
        mvpolyPrimeAevalDef_2 n s k p z ρ u g τ γ := by
  intro F hF
  by_contra aux_sym_8036
  obtain ⟨i, hi, G, hG, h_step_41509⟩ := ne_zero_of_prime_lem_5 p _ τ γ _ _ s F hF aux_sym_8036
  have hk : 1 ≤ k := hn.trans_le hnk
  have aux_sym_6804 : 0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)) hN
  have three : 3 * e ≤ auxDef_348 k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) aux_sym_10411
  let i' : Fin s := ⟨i, hi⟩
  have aux_sym_10209 := aux_lem_14811 aux_lem_9297 aux_lem_12742 aux_lem_12918
      aux_lem_32959
      aux_lem_25339 aux_lem_12684 ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' h_step_34073
    (fun c => (hρ c).1) hu hp hN aux_sym_4271 hy i' (fun _ => G) (fun _ => hG)
  have aux_sym_398 : ev (aux_sym_7932 p) (aux_sym_7386 ι κ φ n s) (wittDef_21 p (aux_sym_7932 p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (auxDef_305 k s (i' + 1) N), algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [of_prime_lem_90 p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_step_41509
  obtain ⟨-, ok, short, -⟩ := AuxNs2484.aux_lem_10638 _
      ((aux_lem_9160 ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := aux_sym_8186.lower (.inr (.inl i')) (aux_sym_7844 κ i') _ (auxDef_14131 κ n x i') _
      ⟨_, MvpolyNnrealNs.aux_mem_lem_194 i'⟩
    (aux_le_lem_285 (ι := ι) (B := aux_sym_319.auxDef_4559 ι n s k) he i').1 ok short aux_sym_398 fun R
        hR => aux_sym_10209 R
      (mem_of_prime_finset_lem_6 p _ (aux_sym_7844 (ι := ι) (φ := φ) κ i') aux_sym_6804.le
          (three.trans (aux_le_lem_3134 hL.pos _)) hR).1
      (mem_of_prime_finset_lem_6 p _ (aux_sym_7844 (ι := ι) (φ := φ) κ i') aux_sym_6804.le
          (three.trans (aux_le_lem_645 k s _)) hR).2
  exact low.not_gt (lt_of_mvpoly_eval_lem span hL hk hn hρ hu hp aux_sym_6804 hy he aux_sym_10411 aux_sym_4685 aux_sym_8186 aux_sym_4142 aux_sym_3898 hR i')

theorem of_card_lem_43 (span : AuxNs4345) {J₀ J₁ Q : ℕ} (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * AuxNs32.sz k ≤ J₁) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : aux_decl_998 ι κ φ n s k) (he : 0 ≤ e)
    (aux_sym_10411 : (2 * s + 8) * e ≤ auxDef_348 k s) (aux_sym_4685 :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / auxDef_348 k s) ≤ AuxNs32.sz k)
    (hF : ∀ x : auxDef_1677 ι φ s k, (listDef_46 ι κ φ n s k x).AuxNs406 →
        (∀ l, (listDef_46 ι κ φ n s k x).τ l ≤ 1) →
      auxDef_7664 (listDef_46 ι κ φ n s k x) (auxDef_13487 e) e →
          primeDef_20 (listDef_46 ι κ φ n s k x) (auxDef_13487 e) e J₀ Q) :
    mvpolyPrimeLogDef_3 ι κ φ n s k J₁ ((Q + 1) * AuxNs32.sz k) := by
  intro J pl w g τ γ M hJ₁ hτ aux_sym_7039 hM h_step_19980
  have h_step_35628 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have aux_sym_5952 : (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have aux_sym_6640 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := aux_lem_9160 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_step_44336 : 1 ≤ AuxNs32.sz k := le_trans aux_sym_6640 hk.le
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_step_44336) aux_sym_5952
  obtain ⟨x, hA, hG, -⟩ := aux_lem_11513 ι φ s k hι hφ aux_sym_6640 hs g τ γ
      (fun j f => aux_sym_17 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((aux_sym_7039 j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_15765.le, by
      rw [div_le_iff₀ h_step_15765]; linarith [((aux_sym_7039 j hj).1 f).2.2.2]⟩, (aux_sym_7039 j hj).2.2.1,
          (aux_sym_7039 j hj).2.2.2⟩)
  have hM' : aux_sym_17 M ≤ ((listDef_46 ι κ φ n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hF x (hwf x) (aux_lem_3417 ι κ φ n s k x aux_sym_6640)
      (aux_lem_25234 aux_sym_6640 he aux_sym_10411 x) J h_step_35628 M hM hM'
  refine ⟨q, hq, h_step_44009, aux_sym_5010, ?_⟩
  intro y ex ρ h_step_25185 hρ h_step_16510
  obtain ⟨p, hp, N, h_step_3452, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (aux_lem_6242 aux_lem_12176 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x aux_sym_5952 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1⟩) h_step_44009 h_step_25185 (fun i => (hρ i).1) h_step_16510 hA)
  refine ⟨p, hp, h_step_3452, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_3452 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, aux_sym_2075⟩ := AuxNs6789.mvpoly_prime_eq_zero_lem_2 ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) h_step_16510 hz
  obtain ⟨len, aux_sym_8186, rules⟩ := h_step_52211 _ hrep
  exact of_mvpoly_prime_lem_14 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, aux_sym_2075 c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact aux_sym_6640) hkp h_step_47642 aux_sym_4271
        (fun _ _ => Int.ModEq.refl _) he aux_sym_10411 aux_sym_4685 aux_sym_8186
    (dq := fun i f => aux_sym_17 (w i f) / J) (fun _ _ => rfl) hG rules hA

end

theorem aux_le_lem_2767 {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (auxDef_9770 s k : ℝ)) ≤
    auxDef_348 k s := by
  have q := aux_le_lem_4403 k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ auxDef_9770 s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k +
          2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [auxDef_9770, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [aux_eq_lem_451 k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold auxDef_9770; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem aux_le_lem_2929 {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / auxDef_348 k s) ≤
        aux_sym_6479.auxDef_11267 a s n k := by
  have q := aux_le_lem_4403 k
  have hX := aux_le_lem_6802 (s := s) hk le_rfl
  rw [aux_eq_lem_451 k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤
      aux_sym_6479.auxDef_11267 a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize aux_sym_6479.auxDef_11267 a s n k = R at h
  exact_mod_cast h

theorem of_card_lem_78 (hS : aux_sym_9444.auxDef_2544 aux_sym_9444.aux_sym_9927) (ι κ φ : Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k) (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * aux_sym_6479.auxDef_11267 a s n k ≤ J₁)
    (hF : ∀ (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ), T.n = n → T.k =
        aux_sym_6479.auxDef_11267 a s n k → T.AuxNs406 →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2 * s + 3) * a → 4 ≤ auxDef_9770 s k →
      auxDef_7664 T aux_sym_5190 (1 / auxDef_9770 s k) → primeDef_20 T aux_sym_5190 (1 / auxDef_9770 s k) J₀ Q) :
    mvpolyPrimeLogDef_3 ι κ φ n s k J₁ ((Q + 1) * aux_sym_6479.auxDef_11267 a s n
        k) := by
  letI := auxDef_12465 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have aux_sym_9646 : aux_decl_998 ι κ φ n s k :=
    of_card_lem_67 hι hκ hφ ha hak hn hnk hs
        (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (aux_sym_9444.aux_sym_9927 (Fintype.card ι) n (auxDef_4674 k s))
          (aux_sym_5025 (Fintype.card ι) n (auxDef_4674 k s)))
  have four : 4 ≤ auxDef_9770 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine of_card_lem_43 (aux_lem_28504 a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk aux_sym_9646
    (by positivity) (aux_le_lem_2767 hk hs) (aux_le_lem_2929 hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (AuxNs6835 ι κ φ s) ≤ _
  exact card_le_lem_218 hι hκ hφ ha

theorem aux_lem_8603 : auxDef_789 := fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
  of_card_lem_78 hS ι κ φ hι hκ hφ ha hak hn hnk hs
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
    fun T aux_sym_5190 h_step_30236 h_step_35489 wf hτ hc hE sp => by simpa only [h_step_30236, h_step_35489] using hF T aux_sym_5190 _ _ wf hτ hc hE sp

end aux_sym_4781.AuxNs6241
