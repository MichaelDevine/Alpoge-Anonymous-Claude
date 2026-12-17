import Proofs.MvPolynomial.MvpolyMatrixSubmonoid
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}

theorem aux_eq_lem_3614 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (γ : aux_sym_5458 g) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) : sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (aux_sym_4350 g).2.2.2 γ v aux_sym_6589
  rw [← fromBlocks_toBlocks (aux_sym_2041 ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem continuous_lem_166 : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem aux_lem_22949 {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : aux_sym_907 K c lam) (hc : c ≤ c') : aux_sym_907 K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem aux_lem_21028 {τ : aux_sym_3628 g} {Y Y' : ℝ} (h : aux_sym_270 τ Y) (hY : Y ≤ Y') : aux_sym_270 τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem prime_exp_le_lem_3 {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → p i l)
    (h' : ∀ i, ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → p' i l) :
    ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b aux_sym_8407 aux_sym_6691 aux_sym_5404 using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (aux_sym_8407 i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (aux_sym_6691 i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), aux_sym_5404 i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem aux_sym_3431 : auxDef_11621 := by
  intro aux_sym_4350 _ aux_sym_6178 aux_sym_3211 aux_sym_7970 g c₀ d _
  obtain ⟨c1, h1⟩ := aux_sym_6178 g c₀
  obtain ⟨c2, h2⟩ := aux_sym_3211 g c₀
  obtain ⟨aux_sym_10146, h3⟩ := aux_sym_7970 g c₀
  refine ⟨(c1 + 2) * (c2 + aux_sym_10146) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 => ?_⟩
  obtain ⟨r, y, n, β, aux_sym_5201, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807
  refine ⟨r, y, n, β, aux_sym_5201, T, hP, fun s hs 𝔥 N v K κ aux_sym_8407 aux_sym_6691 aux_sym_5404 => ?_⟩
  by_cases aux_sym_4595 : aux_sym_270 (sym (auxDef_10143 false s.2.1)) (X ^ ((c1 + 2) * (c2 + aux_sym_10146) + 2))
  · exact Or.inl aux_sym_4595
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have aux_sym_6200 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + aux_sym_10146, ¬ aux_sym_270 (sym (auxDef_10143 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => aux_sym_4595 (aux_lem_21028 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ aux_sym_6200 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ aux_sym_6200 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + aux_sym_10146, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ aux_sym_6200) hc))
  have hN := aux_sym_5404.trans (Real.exp_le_exp.2 hXY)
  have aux_sym_3753 : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((prime_exp_le_lem_3 (B := (X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) _ _ (fun i => ?_) fun i => ?_).imp
    fun aux_sym_2733 h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, AuxNs6770 (fun u => auxDef_10143 false (β i u).1) b ∧ AuxNs6770 (fun u => auxDef_10143 true (β i u).1) (auxDef_2809 (κ i) b)
    swap
    · exact ⟨1, one_pos, aux_sym_3753, fun _ _ _ h => absurd h hb⟩
    by_cases aux_sym_8036 : auxDef_10143 true s.2.1 = auxDef_2809 (κ i) (auxDef_10143 false s.2.1)
    · exact ⟨1, one_pos, aux_sym_3753, fun _ _ _ _ h => absurd aux_sym_8036 h⟩
    obtain ⟨b, l1, aux_sym_1247⟩ := hb
    have hk := aux_eq_lem_3614 aux_sym_4350 (κ i) l1.1
    obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := (h2 Γ ρ (aux_sym_9687 S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ aux_sym_8407 aux_sym_6691 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (auxDef_10143 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuous_lem_166.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuous_lem_166.tendsto _).comp aux_sym_1247.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.aux_sym_1028 i).2 (t * I) (by simpa [AuxNs14] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ aux_sym_1247)
      fun h => aux_sym_8036 (((aux_sym_4350 g).2.1 _).1.symm.trans (congrArg aux_sym_1184 h))).resolve_left (hno _ (by omega))
    exact ⟨aux_sym_2733, n1, aux_sym_6544.trans (hB _ (by omega)), fun l hl hd _ _ v' => aux_lem_22949 (aux_sym_1186 l hl hd v') (by nlinarith)⟩
  · by_cases aux_sym_8036 : ρ false (T i) = 1
    · exact ⟨1, one_pos, aux_sym_3753, fun _ _ _ h => absurd aux_sym_8036 h⟩
    obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := (h3 Γ ρ (aux_sym_9687 S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ aux_sym_8407 aux_sym_6691 hN (hE i false).1
      aux_sym_8036 (hP.aux_sym_3790 i false).1 (hP.aux_sym_3790 i false).2).resolve_left (hno _ (by omega))
    exact ⟨aux_sym_2733, n1, aux_sym_6544.trans (hB _ (by omega)), fun l hl hd _ => aux_lem_22949 (aux_sym_1186 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) := by gcongr <;> linarith
      _ = _ := by ring

end aux_sym_9078.aux_sym_6091
