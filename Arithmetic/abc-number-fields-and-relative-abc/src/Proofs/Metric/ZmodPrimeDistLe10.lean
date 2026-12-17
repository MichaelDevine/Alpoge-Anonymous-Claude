import Proofs.Topology.ZmodFilterDist3

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

private theorem aux_lem_14300 [K : AuxNs34] {n a : ℕ} {s : Sc} [aux_sym_2357.aux_sym_5701 (n : ℝ)] (h : AuxNs331 n a s)
    (aux_sym_10106 : aux_decl_268 s ^ 6 ≤ aux_decl_401 n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ aux_decl_268 s ∧ 0 < aux_decl_401 n a s ∧ aux_decl_268 s * aux_decl_401 n a s ≤ 1 ∧ aux_decl_268 s ^ 6 ≤
        aux_decl_401 n a s * s.lam ∧
      aux_sym_358 n a s * aux_decl_268 s = aux_decl_401 n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, aux_sym_8854, hbe, -⟩ := h.ok
  unfold AuxNs34.T at hT
  have hm : (n : ℝ) ≤ K.m := aux_sym_2357.aux_sym_5701.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have aux_sym_8728 : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ aux_decl_268 s := by nlinarith
  have aux_sym_799 : 1 ≤ aux_decl_268 s := by nlinarith
  have aux_sym_9449 : 0 < aux_decl_268 s := by linarith
  have hinv : (aux_decl_268 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_799
  have he0 : 0 < aux_decl_401 n a s := by unfold aux_decl_401 aux_sym_5656; positivity
  have he1 : aux_decl_401 n a s ≤ (aux_decl_268 s)⁻¹ := by
    unfold aux_decl_401 aux_sym_5656
    simpa using pow_le_pow_of_le_one (by positivity) hinv
        (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : aux_decl_268 s * aux_decl_401 n a s ≤ 1 := by
    calc aux_decl_268 s * aux_decl_401 n a s ≤ aux_decl_268 s * (aux_decl_268 s)⁻¹ := mul_le_mul_of_nonneg_left he1 aux_sym_9449.le
      _ = 1 := mul_inv_cancel₀ aux_sym_9449.ne'
  have h_step_22516 : aux_decl_401 n a s ≤ 1 := he1.trans hinv
  have aux_sym_2961 : 1 ≤ s.lam := (one_le_pow₀ aux_sym_799).trans aux_sym_8854
  have aux_sym_7858 : aux_decl_401 n a s ^ 3 ≤ aux_decl_401 n a s := by
    calc aux_decl_401 n a s ^ 3 = aux_decl_401 n a s * aux_decl_401 n a s ^ 2 := by ring
      _ ≤ aux_decl_401 n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le h_step_22516) he0.le
      _ = aux_decl_401 n a s := mul_one _
  refine ⟨ht, he0, hte, aux_sym_10106.trans (mul_le_mul_of_nonneg_right aux_sym_7858 (by linarith)), ?_, aux_sym_2961, ?_⟩
  · unfold aux_sym_358; field_simp
  · exact (pow_le_pow_right₀ aux_sym_2961 (by have := K.fld_299; omega)).trans hbe

private theorem aux_le_lem_9626 {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N)
    (he : 0 < ε)
    (hte : t * ε ≤ 1) (aux_sym_10106 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have aux_sym_799 : 1 ≤ t := by nlinarith
  have aux_sym_9449 : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le aux_sym_799) hte
  have aux_sym_7625 : t ≤ t ^ 6 := le_self_pow₀ aux_sym_799 (by norm_num)
  have h_step_17229 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) aux_sym_10106)
  have hlt : t ^ 6 ≤ l := aux_sym_10106.trans (by nlinarith)
  have aux_sym_2961 : 1 ≤ l := aux_sym_799.trans (aux_sym_7625.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact aux_sym_7625.trans aux_sym_10106) aux_sym_9449
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2
      (by nlinarith [mul_pos aux_sym_9449 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq h_step_17229.le
  have h_step_29505 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_step_16304 : t * τ ≤ t * (τ * t) := by nlinarith
  have h_step_55138 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ aux_sym_799
  have h_step_38456 : 2 ≤ l * t ^ 2 := by nlinarith
  have aux_sym_5470 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
  have h_step_42793 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have aux_sym_10256 : 0 ≤ l ^ 5 := by positivity
  have h_step_537 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ aux_sym_10256
  have aux_sym_6523 : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith,
      ?_, aux_sym_2961⟩
  · nlinarith [pow_le_pow_right₀ aux_sym_2961 (show 5 ≤ 255 by norm_num),
        pow_le_pow_right₀ aux_sym_2961 (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ h_step_17229]
    nlinarith

private theorem aux_le_lem_6667 [AuxNs34] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ aux_decl_268 s) :
    ((s.aux_sym_9989 / aux_sym_2232 (aux_sym_36 s) s.aux_sym_9989 : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : aux_sym_36 s ≤ 1 := by unfold aux_sym_36; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have h_step_25833 : 0 ≤ aux_sym_36 s := by unfold aux_sym_36; positivity
  have h_step_8977 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((aux_sym_2232 (aux_sym_36 s) s.aux_sym_9989 : ℝ≥0) : ℝ) = s.lam * (1 - aux_sym_36 s / 4) := by
    rw [aux_sym_2232, h_step_8977, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, h_step_8977, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem aux_lem_21534 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124)
    (h_step_46612 : distFinsetDef_2)
    (h_step_27780 : AuxNs4637) (h_step_31890 : AuxNs2732) (h_step_33721 : AuxNs6589)
    (h_step_51391 : AuxNs997)
    (h_step_36318 : zmodPrimeNnrealDef_8) (h_step_12515 : zmodPrimeNnrealDef_7) : auxDef_3008 := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [auxDef_161, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, aux_sym_10106, -, -, -, aux_sym_2965, aux_sym_5417⟩ := h_step_31005 hadm
  obtain ⟨ht, he0, hte, h_step_25839, hτ, aux_sym_2961, h_step_27776⟩ := aux_lem_14300 hadm aux_sym_10106
  have aux_sym_799 : 1 ≤ aux_decl_268 s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ aux_sym_2961).trans h_step_27776
  have hmono : Monotone fun k => (s.aux_decl_53 n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := aux_sym_2965 k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.aux_decl_53 n 10 k) : (0 : ℝ) ≤ _)]
  have h_step_17229 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(aux_decl_268 s * aux_decl_401 n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) h_step_17229
    refine ⟨fun _ _ => 0, fun _ g _ _ => aux_sym_9332 g, AuxNs6603.aux_lem_362 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.aux_sym_256 hA).mono (by positivity) (by positivity),
          AuxNs6603.aux_lem_362 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [aux_sym_10645, AuxNs355.aux_eq_lem_16652 ((aux_lem_2902 (X := (𝒮 p).W.M.F)).1.aux_sym_571 aux_lem_2902.2)
          (fun g => aux_sym_9332 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.auxDef_6224 p.1 0) ((𝒮 p).aux_decl_62 ((fun _ => (0 : (𝒮 p).W.M.F)) (aux_sym_27 p.1 0 ∘ E)))
            = aux_sym_2804 (A.auxDef_6224 p.1 (0 : A.M.F)) := by rw [AuxNs2966.aux_eq_zero_lem_633]; rfl
        _ = aux_sym_2804 (0 : A.M.F) := (aux_eq_lem_3563 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := h_step_46612 T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (AuxClass.size (k : aux_sym_247))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ aux_sym_9859 (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.aux_sym_9989 / aux_sym_2232 (aux_sym_36 s) s.aux_sym_9989
  have hρ : (ρ : ℝ) ≤ 2 := aux_le_lem_6667 aux_sym_2961 aux_sym_799
  obtain ⟨hN2, aux_sym_4271, aux_sym_9796, h_step_32709, aux_sym_8366, h_step_22137, hR, hB, hti, -⟩ :=
    aux_le_lem_9626 (N := n) ht (Nat.cast_nonneg _) he0 hte h_step_25839 hτ hρ
  replace hti : s.aux_sym_1530 1 ≤ aux_decl_401 n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.aux_decl_53 n 10 (2 * n + 50)
  have aux_sym_5010 : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, AuxNs86 (aux_sym_9859 (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := h_step_19843 hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨aux_sym_1069.of_finset_lem_390 _, hx ▸ AuxNs325.aux_lem_11655 (aux_sym_5010 i) _,
      (aux_lem_5172 _).1.smul ρ _ ((hst.fix p).mono (DistNnrealNs3.aux_lem_31701 (Finset.subset_insert _ _))),
          ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := aux_sym_2965 (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.aux_decl_53 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) :=
          Real.log_nonneg (by exact_mod_cast (aux_sym_5010 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := aux_sym_5010 i; exact_mod_cast (show 0 < size n s i by omega))
                (hmono (Nat.sub_le _ _))
        _ ≤ aux_decl_268 s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.aux_sym_6188.2.2
  choose Y hY using fun p => h_step_31890 s.aux_sym_9989 (hsrc p)
  have h_step_23980 : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := aux_sym_2965 (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.aux_decl_53 n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.aux_decl_53 n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.aux_decl_53 n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have aux_sym_1714 : m * s.J ^ 5 ≤ size n s n := by
    have h1 := aux_sym_2965 (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.aux_decl_53 n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have h_step_52168 : AuxNs6603 (2 * aux_decl_401 n a s) fun p => dist (A.auxDef_6224 p.1 (ρ • u)) ((𝒮 p).aux_decl_62 (ρ • uo p)) ≤
      ρ * aux_sym_358 n a s ∧
      AuxStruct325 (aux_sym_9859 (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * aux_sym_358 n a s)) ∧
      aux_sym_9554 (aux_sym_9859 (insert (c.name n) I)) x (ρ • uo p) (fun E => s.aux_sym_9989 • (T.low p).G j E)
               (2 * aux_sym_358 n a s) :=
    (hst.good.aux_decl_400 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, aux_sym_5649, -, -⟩ := h_step_19843 hadm p
      have h_step_15334 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.aux_sym_6188
        nlinarith
      obtain ⟨hP, hL⟩ := h_step_27780 (T.low p) c hnum aux_sym_5649 h_step_23980 aux_sym_5010 hst.mem hnI
          (hst.fix p) hab hpp aux_sym_1714 h_step_15334 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [aux_sym_279.eq_of_nnreal_lem_449, AuxNs2966.eq_of_nnreal_lem_250, aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨h_step_11788, hlift⟩ := h_step_33721 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans h_step_27776)
    hsrc hY (h_step_52168.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * aux_decl_401 n a s + (2 * aux_decl_401 n a s + 3 * s.aux_sym_1530 1) ≤ 9 * aux_decl_401 n a s := by linarith
  have aux_sym_5204 : 2 * aux_decl_401 n a s + 2 * s.aux_sym_1530 1 ≤ 9 * aux_decl_401 n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (h_step_52168.aux_decl_400 h_step_11788).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_,
      fun V hV h_step_13759 => ?_⟩
  · obtain ⟨hnum, aux_sym_5649, -, -⟩ := h_step_19843 hadm p
    have low := h_step_36318 hnum hj (hsrc p) (hY p) (AuxNs2796.of_nnreal_lem_113 ((T.low p).good j).aux_sym_2841 _)
      ((((T.low p).good j).aux_sym_10656 aux_sym_5649).smul _) hlo
    have up := h_step_51391 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans aux_sym_9796⟩
    have e := h_step_12515 (T.high p) E' (aux_sym_1069.aux_sym_10511 h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans aux_sym_4271
  · obtain ⟨w, hw, hl⟩ := hlift V hV h_step_13759
    exact ⟨w, hw.mono aux_sym_8366 h_step_22137, hl.mono aux_sym_5204 h_step_32709⟩

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656)

private theorem eq_of_prime_lem_154 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}
    {η l : ℝ}
    (L : AuxNs896 D η l) (j : ℕ) : aux_decl_293 L 0 j = L.G j := by
  cases j <;> rfl

private theorem aux_le_lem_9053 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ aux_sym_197 η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem aux_lem_13507 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124)
    (h_step_42494 : AuxNs5809) :
    auxDef_9060 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V aux_sym_1480 hV
  have hs : aux_sym_5167.aux_sym_2357.AuxNs6177 s := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_20 s adm.ok
  obtain ⟨h_step_55001, h_step_32546, -, unit, h_step_35903, h_step_52331, -, -⟩ := h_step_31005 adm
  obtain ⟨y, eqv, aux_sym_3679, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have aux_sym_5952 := hs.J
  have h_step_8977 := hs.aux_sym_9989
  have hbase : 1 ≤ s.aux_sym_363 n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V aux_sym_1480 fun ω => (hV ω).trans (by
    exact_mod_cast AuxNs423.aux_lem_21235 hbase (by unfold ex; omega))
  have h_step_51659 : (1 : ℝ) ≤ aux_sym_2818 n a s := by exact_mod_cast h_step_55001
  have hΘ : 1 ≤ aux_sym_5421 a s := by linarith
  have hε0 : 0 < aux_decl_401 n a s := hs.aux_lt_lem_457 _
  have hinv : (aux_decl_268 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have aux_sym_3785 : aux_decl_401 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : aux_decl_401 n a s ≤ √(aux_decl_268 s * aux_decl_401 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_step_12723 : aux_sym_5421 a s ^ j ≤ aux_sym_5421 a s ^ n := pow_le_pow_right₀ hΘ hj
  have h_step_54353 : 0 ≤ aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) := by positivity
  have h_step_24436 : aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * aux_sym_5421 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right h_step_12723 (Real.sqrt_nonneg (aux_decl_268 s * aux_decl_401 n a s))
    nlinarith
  have h_step_4308 : 0 < aux_sym_5656 s a := hs.aux_lt_lem_457 a
  have aux_sym_4735 : aux_sym_5656 s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have h_step_31211 : aux_decl_268 s ^ a * aux_sym_5656 s a = 1 := by
    rw [aux_sym_5167.aux_sym_2357.aux_sym_5656, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : aux_sym_5421 a s * aux_sym_5656 s a ^ 2 = aux_decl_268 s ^ 2 := by
    calc aux_sym_5421 a s * aux_sym_5656 s a ^ 2 = aux_decl_268 s ^ 2 * (aux_decl_268 s ^ a * aux_sym_5656 s a) ^ 2 := by rw [aux_sym_5421]; ring
      _ = aux_decl_268 s ^ 2 := by rw [h_step_31211]; ring
  have hXE : aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * 10000 ≤ aux_sym_5656 s a ^ 2 := by
    have : aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * aux_decl_268 s ^ 2 ≤ aux_sym_5656 s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have h_step_28925 : aux_sym_5421 a s ^ j * aux_decl_401 n a s ≤ aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have aux_sym_8854 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h_step_4305 : 100 ≤ aux_sym_5656 s a * s.lam := by
    have := adm.ok.aux_le_lem_3895 aux_sym_8854
    rw [pow_succ] at this
    nlinarith
  have h_step_14613 : aux_sym_5421 a s ^ j ≤ s.lam := by
    rw [aux_sym_5421, ← pow_mul]
    refine adm.ok.aux_le_lem_3895 ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : aux_sym_4191 10 s.J, (distDef_23 (aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * s.lam)
      (fun E => s.aux_sym_9989 • (T.low p).G j E) (y p) ∧
      (distDef_23 (aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * s.lam) (y p) fun E =>
          s.aux_sym_9989 • aux_decl_293 (T.high p) (j - j) j E) ∧
      ∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (y p E)) ≤ 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam)) →
      ∀ E, AuxNs2909 E → dist (y p E) (s.aux_sym_9989 • (T.low p).G j E) ≤ 3 / 5 * aux_sym_5656 s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, eq_of_prime_lem_154] at up
    have h_step_39883 : 0 ≤ aux_sym_36 s := by unfold aux_sym_36; positivity
    have h_step_41004 : aux_sym_36 s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h_step_27993 : (2 : ℝ) / aux_sym_2818 n a s ≤ 2 := div_le_self (by norm_num) h_step_51659
    have aux_sym_10764 : 0 ≤ aux_sym_197 (aux_sym_3741 n a s) :=
      aux_le_lem_9053 (add_nonneg h_step_39883 (by positivity)) (show aux_sym_36 s + 2 / aux_sym_2818 n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_10615 n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h_step_29697 : (j : ℝ) * aux_sym_36 s ≤ 1 :=
      calc (j : ℝ) * aux_sym_36 s ≤ aux_decl_268 s * (aux_decl_268 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h_step_39883
        _ = (aux_decl_268 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have aux_sym_2220 := h_step_42494 (T.high p) (T.low p) (h_step_19843 adm p).2.2.1 (h_step_19843 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' aux_sym_10764).trans h_step_52331)
      ((mul_le_mul_of_nonneg_left hs.aux_sym_5122 (Nat.cast_nonneg j)).trans h_step_29697) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (aux_sym_197 (aux_sym_3741 n a s) - aux_sym_197 (aux_sym_36 s)) ≤ aux_sym_5656 s a ^ 2 / 4 := by
      rcases le_total 0 (aux_sym_197 (aux_sym_3741 n a s) - aux_sym_197 (aux_sym_36 s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans h_step_35903
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.aux_sym_9989 • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at aux_sym_2220 ⊢
    rw [h_step_8977] at aux_sym_2220
    set X := aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s)
    have h_step_17229 : 0 ≤ s.lam := by linarith [sq_nonneg (aux_decl_268 s)]
    have hν : X * s.lam + 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right h_step_28925 h_step_17229]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h_step_4308.le aux_sym_4735]
    have h₂ : (X * s.lam + 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * aux_sym_5656 s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hX1 h_step_54353]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * aux_sym_5656 s a ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * aux_sym_5656 s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (aux_sym_5656 s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * aux_sym_5656 s a ^ 2) := by linarith
        _ ≤ (3 / 5 * aux_sym_5656 s a * s.lam) ^ 2 := by linarith [sq_nonneg (aux_sym_5656 s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have h_step_17229 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < aux_decl_268 s)
                                        (by linarith : (0 : ℝ) < aux_decl_268 s)]
  have h_step_2706 : s.aux_sym_9989 ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h_step_8977; linarith
  have aux_sym_1834 : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (9 * aux_sym_5421 a s ^ j * aux_decl_401 n a s + 9 * aux_sym_5421 a s ^ j * aux_decl_401 n a s)
      (aux_sym_5421 a s ^ j * aux_decl_401 n a s + 3 / 5 * aux_sym_5656 s a) (s.aux_sym_9989⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine AuxNs6603.mono (AuxNs6603.aux_decl_400 lift aux_sym_3679) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (AuxNs4037.aux_lem_6633 hj hE.1)
    rw [← (𝒮 p).dist_eq_lem_118, AuxNs2966.eq_of_nnreal_lem_250] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := aux_sym_10020.dist_eq_of_nnreal_lem s.aux_sym_9989 (A.auxDef_6224 p.1 (s.aux_sym_9989⁻¹ • u)) ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))
    rw [aux_sym_279.eq_of_nnreal_lem_449, smul_smul, mul_inv_cancel₀ h_step_2706, one_smul, h_step_8977, ← aux_sym_279.eq_of_nnreal_lem_449,
        T.link p j] at h₃
    show dist _ ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) h_step_17229
  have aux_sym_2947 : aux_sym_5656 s a ^ 2 ≤ aux_sym_5656 s a := pow_le_of_le_one h_step_4308.le aux_sym_4735 two_ne_zero
  have h_step_49224 : 100 * aux_sym_5656 s a ≤ 1 := hs.aux_le_lem_10239 adm.accuracy
  obtain ⟨G, hG, aux_sym_1173⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1
      (aux_sym_5167.aux_sym_2357.eventually_eq_zero_lem_3 (n := n) hA (le_refl 10) 1
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.fld_2418 _ hj E hE).2, aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.prime_eventually_le_lem n) s adm.ok
          (𝒮 p).T j hj E hE,
        (((𝒮 p).T.aux_sym_10068 _ hj).aux_sym_3123 E hE).aux_sym_181⟩) aux_sym_1480 (by linarith) (by linarith)
            (hu.smul hA s.aux_sym_9989⁻¹) aux_sym_1834
  have hti : s.aux_sym_1530 1 * (aux_sym_5656 s a * s.lam) = aux_sym_5656 s a := by
    rw [show s.aux_sym_1530 1 * (aux_sym_5656 s a * s.lam) = aux_sym_5656 s a * (s.lam * s.aux_sym_1530 1) by ring, hs.aux_eq_lem_7246, mul_one]
  have h_step_46736 := mul_le_mul_of_nonneg_left h_step_4305 (hs.aux_lt_lem_822 1).le
  refine ⟨G, hG.mono le_rfl ?_, aux_sym_1173.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h_step_8977]
  calc s.lam⁻¹ * (3 * aux_sym_5421 a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.aux_sym_7269]
    _ = s.lam ^ 256 := by ring
end aux_sym_5167.E.AuxNs6906

end

end
