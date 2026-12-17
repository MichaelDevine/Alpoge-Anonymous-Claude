import Proofs.WittVector.WittNumberFieldPlace20

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3129

theorem aux_sym_6652 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end AuxNs3129

theorem aux_lem_17051 (h₁ : submoduleAlgHomPrimeDef_2) (h₂ : primeDef_31) (h₃ : AuxNs5944)
    (h₄ : AuxNs3678)
    (h₅ : primeDef_164) (h₆ : primeDef_48) (h₇ : wittMvpolyPrimeDef_28) : mvpolyPrimeDef_14 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl : ι → auxDef_3217 ι s) with hψ
  have h_step_3248 : k ≤ k' := by omega
  have hd : (submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k).map ψ.toLinearMap ≤
      submoduleDef_45 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    have := (h₂ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k).map ψ.toLinearMap ≤
      submoduleDef_45 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p) 1 k' :=
    hd.trans (AuxNs3129.aux_sym_6652 p _ _ _ (by exact_mod_cast h_step_3248))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (aux_sym_3790 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p))
      (mvpolyDef_63 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)) := fun i =>
    h₇ p ι (auxDef_3217 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) κ (auxDef_6829 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p))
        (mvpolyDef_63 ρ u m i))
    h_step_3248 hr
  have aux_sym_5060 := h₁ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) κ (auxDef_6829 κ s) Unit n k k' s ψ _ _ τ
      (auxDef_6204 τ) γ
    (fun j => γ j / 2) (fun j _ => aux_sym_2528 p _ _ (X (u j)) ^ g j)
    (fun j _ => aux_sym_2528 p _ _ (X (auxDef_12958 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ wittMvpolySubmoduleDef_24 p n k' (mvpolyDef_63 ρ u m) (auxDef_12958 u s) g (auxDef_6204 τ)
        (fun j => γ j / 2) s :=
      aux_sym_5060 (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) n Sum.inl τ (auxDef_6204 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [auxDef_6204]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (aux_sym_2528 p _ _ (X (u j)) ^ g j) = aux_sym_2528 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : auxDef_12958 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [auxDef_12958, hj]
    rw [hb]
    refine h₄ p (auxDef_3217 ι s) (auxDef_6829 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvpolyDef_63]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 MvPolynomial NumberField aux_sym_349

private lemma aux_le_lem_5538 {x t J L : ℝ} (aux_sym_5952 : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem aux_lem_865 : numberFieldLogDef_30 := by
  intro F _ _ ι s J z u τ U V aux_sym_5952 hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change aux_sym_2211 (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change aux_sym_2211 (U j) ≤ 1 / 4 * (2 * J)
      exact aux_le_lem_5538 aux_sym_5952 hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change aux_sym_2211 (V j) ≤ 1 / 4 * (2 * J)
      exact aux_le_lem_5538 aux_sym_5952 hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 MvPolynomial NumberField aux_sym_349

namespace AuxNs296

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x :=
  Real.log_nonneg (le_max_left _ _)

theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, house]

theorem aux_eq_zero_lem_938 : aux_sym_2211 (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [aux_sym_2211, h]

theorem aux_sym_2589 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem of_mvpoly_lem_85 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (aux_sym_5952 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : numberFieldMvpolyCoeffDef_7 k Q J P) :
    numberFieldMvpolyCoeffDef_7 (auxDef_5527 k) Q' (2 * J) (rename (Sum.inl : ι → auxDef_3217 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold auxDef_5527
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * aux_sym_2211 x ≤ J → (Q' : ℝ) * aux_sym_2211 x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * aux_sym_2211 x ≤ Q * aux_sym_2211 x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (aux_le_lem_8466 x)
      linarith
    rcases aux_sym_2589 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, aux_eq_zero_lem_513]; linarith

theorem aux_sym_9657 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_step_26865 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_step_26865, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end AuxNs296

open AuxNs296 in
theorem aux_lem_5491 : numberFieldMvpolyEvalDef_4 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ aux_sym_5952 hρ hm i
  rcases i with i | j
  · refine ⟨of_mvpoly_lem_85 hk hQ aux_sym_5952 (ρ i) (hρ i).1, ?_⟩
    simp only [mvpolyDef_63, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvpolyDef_63, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold auxDef_5527; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold auxDef_5527; nlinarith
    · simp only [mvpolyDef_63, Sum.elim_inr]
      rcases aux_sym_9657 (m j) (x := (Sum.inl (u j) : auxDef_3217 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, aux_eq_zero_lem_938]; linarith
      · rw [h, aux_eq_zero_lem_513]; linarith
    · simp [mvpolyDef_63, auxDef_10818, (hm j).1]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open NumberField

private theorem aux_le_lem_3195 (a b : ℤ) : aux_sym_5167.aux_sym_17 (a * b) ≤ aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem le_of_number_field_lem_76 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    aux_sym_4393 (x * y) ≤ aux_sym_4393 x + aux_sym_4393 y := by
  unfold aux_sym_4393
  rw [map_mul, ← add_div]
  gcongr
  exact aux_le_lem_3195 _ _

private theorem sum_prod_le_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : aux_sym_4393 (∏ i ∈ t, f i) ≤ ∑ i ∈ t, aux_sym_4393 (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_4393, aux_sym_5167.aux_sym_17]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (le_of_number_field_lem_76 _ _).trans (add_le_add le_rfl ih)

private theorem aux_eq_lem_14436 (k : ℕ) : (auxDef_5527 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [auxDef_5527]

theorem aux_lem_31604 : numberFieldRingHomComplexDef_19 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk aux_sym_5952 hL h_step_25017 hM h_step_19980 hm
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_17142 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_step_9361⟩ := h_step_25017 j hj
    obtain ⟨-, h_step_43223, aux_sym_5417, -⟩ := hm ⟨j, hj⟩
    have aux_sym_2202 : auxDef_10818 z U V (auxDef_12958 u s j) = U ⟨j, hj⟩ := by simp [auxDef_12958, hj, auxDef_10818]
    rw [aux_sym_2202]
    refine ⟨?_, h_step_43223, div_nonneg hγ zero_le_two, ?_⟩
    · unfold auxDef_5527
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (aux_sym_4393 (U ⟨j, hj⟩) / J) := by
        refine h_step_9361.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (aux_sym_4393 (U ⟨j, hj⟩) / (2 * J)) = g j * (aux_sym_4393 (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [aux_eq_lem_14436, h3]
      linarith
  · have hsum : ∑ j, aux_sym_4393 (m j) ≤ J := by
      calc ∑ j, aux_sym_4393 (m j) ≤ ∑ _j : Fin s, Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) := by simp
        _ ≤ J := by
          by_cases h_step_14704 : 0 ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) h_step_14704).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc aux_sym_4393 (M * ∏ j, m j) ≤ aux_sym_4393 M + ∑ j, aux_sym_4393 (m j) :=
          (le_of_number_field_lem_76 _ _).trans (add_le_add le_rfl (sum_prod_le_of_number_field_lem_2 _ _))
      _ ≤ k * J + J := add_le_add h_step_19980 hsum
      _ ≤ (auxDef_5527 k : ℝ) * (2 * J) := by
        rw [aux_eq_lem_14436]
        nlinarith [mul_nonneg (sub_nonneg.2 aux_sym_6640) aux_sym_5952.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 aux_sym_6640) (sub_nonneg.2 aux_sym_6640)) aux_sym_5952.le]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

end
