module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open Polynomial Real aux_sym_5167.V.aux_sym_7037

private theorem of_finset_lem_52 {G K : ℕ → ℕ} {n : ℕ} {J : ℝ} {ι : Type} {T : Finset (ι → ℤ)} (aux_sym_5952 : 0 ≤ J)
    (hK : G n ≤ K n) (h : polyExpFinsetDef G n J T) : polyExpFinsetDef K n J T := by
  have hK' : (G n : ℝ) ≤ K n := by exact_mod_cast hK
  rcases h with h | ⟨p, T', hT', hc, hd, hs⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hK' (exp_pos _).le))
  · refine Or.inr ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hK), fun i => (hd i).trans hK, fun x hx => ?_⟩
    obtain ⟨s, hs₁, hs₂⟩ := hs x hx
    exact ⟨s, hs₁.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right hK' aux_sym_5952)), hs₂⟩

private theorem aux_exists_lem_433 : ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (a b : Ω),
    AlgebraicIndependent ℚ ![a, b] := by
  let K := FractionRing (MvPolynomial (Fin 2) ℚ)
  let Ω := AlgebraicClosure K
  let ψ : MvPolynomial (Fin 2) ℚ →+* Ω := (algebraMap K Ω).comp (algebraMap (MvPolynomial (Fin 2) ℚ) K)
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Ω := MvPolynomial.aeval fun i => ψ (MvPolynomial.X i)
  have hψ : Function.Injective ψ := (algebraMap K Ω).injective.comp (IsFractionRing.injective _ K)
  have he : φ.toRingHom = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (Subsingleton.elim (φ.toRingHom.comp MvPolynomial.C) (ψ.comp MvPolynomial.C)) r
    · simp [φ]
  have hφ : Function.Injective φ := fun x y h => hψ (by rw [← he]; exact h)
  have hX := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map' hφ
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), ?_⟩
  convert hX using 1
  funext i; fin_cases i <;> rfl

private theorem aux_ne_zero_lem_11 {k : ℕ} {I : Set (MvPolynomial (Fin (k + 2)) ℤ)} (hI : AuxNs397 I) : ∃ f ∈ I, f ≠ 0 := by
  by_contra! aux_sym_8036
  obtain ⟨Ω, _, _, _, a, b, hab⟩ := aux_exists_lem_433
  let u : Fin (k + 2) → Ω := Fin.cons a fun _ => b
  exact hI Ω u (fun f hf => by rw [aux_sym_8036 f hf, map_zero]) a (Algebra.subset_adjoin ⟨0, rfl⟩) b
    (Algebra.subset_adjoin ⟨Fin.succ 0, rfl⟩) hab

private theorem of_mvpoly_lem_338 {m : ℕ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} {I' : Set (MvPolynomial (Fin m) ℤ)}
    (c : Fin m → ℕ) (hI : AuxNs397 I) (hlift : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω), IsAlgClosed Ω →
      AuxNs434 I' u → ∃ t, AuxNs434 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) : AuxNs397 I' := by
  intro Ω _ _ _ u hu a ha b hb
  obtain ⟨t, ht⟩ := hlift Ω u inferInstance hu
  have hle : Algebra.adjoin ℚ (Set.range u) ≤
      Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) := by
    refine Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_)
    have h₁ : u i + c i * t ∈ Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) :=
      Algebra.subset_adjoin ⟨i.succ, by simp⟩
    have h₀ : t ∈ Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) :=
      Algebra.subset_adjoin ⟨0, by simp⟩
    have hu : u i = (u i + c i * t) - c i * t := by ring
    rw [hu]
    exact Subalgebra.sub_mem _ h₁ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) h₀)
  exact hI Ω _ ht a (hle ha) b (hle hb)

private theorem mvpoly_aeval_eq_lem_111 {σ Ω : Type} [Field Ω] [CharZero Ω] (x : σ → ℤ) (f : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (fun i => (x i : Ω)) f = (MvPolynomial.aeval x f : Ω) := by
  have h := MvPolynomial.aeval_algebraMap_apply Ω x f
  simpa [Function.comp_def] using h

private def aux_sym_4519 {m : ℕ} (c : Fin m → ℕ) (x : Fin (m + 1) → ℤ) : Fin m → ℤ := fun i => x i.succ - c i * x 0

private theorem aux_eq_lem_13830 {m : ℕ} (c : Fin m → ℕ) {x y : Fin (m + 1) → ℤ} (h : aux_sym_4519 c x = aux_sym_4519 c y)
    (h₀ : x 0 = y 0) : x = y := by
  funext i
  refine Fin.cases h₀ (fun j => ?_) i
  have hj := congr_fun h j
  simp only [aux_sym_4519, h₀] at hj
  linarith

private theorem aux_lem_13002 {m : ℕ} (c : Fin m → ℕ) (x : Fin (m + 1) → ℤ) :
    (Fin.cons (x 0 : ℚ) fun i => ((aux_sym_4519 c x i : ℤ) : ℚ) + (c i : ℚ) * (x 0 : ℚ) : Fin (m + 1) → ℚ) =
      fun i => (x i : ℚ) := by
  funext i
  refine Fin.cases (by simp) (fun j => ?_) i
  simp [aux_sym_4519]

private theorem card_le_of_mvpoly_poly_lem_4 {m n : ℕ} (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ) (ha : a ≠ 0)
    (hF : F.leadingCoeff = MvPolynomial.C a) (hn : F.natDegree ≤ n) (T : Finset (Fin (m + 1) → ℤ))
    (hT : ∀ x ∈ T, F.eval₂ (MvPolynomial.aeval fun i => ((aux_sym_4519 c x i : ℤ) : ℚ)).toRingHom (x 0 : ℚ) = 0) :
    T.card ≤ n * (T.image (aux_sym_4519 c)).card := by
  classical
  refine Finset.card_le_mul_card_image _ _ fun u _ => ?_
  let φ : MvPolynomial (Fin m) ℤ →+* ℚ := (MvPolynomial.aeval fun i => (u i : ℚ)).toRingHom
  have hlc : φ F.leadingCoeff ≠ 0 := by simp [φ, hF, ha]
  have hQ : F.map φ ≠ 0 := by
    intro h
    have hl := leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc
    rw [h, leadingCoeff_zero] at hl
    exact hlc hl.symm
  have hinj : Set.InjOn (fun x : Fin (m + 1) → ℤ => (x 0 : ℚ)) ({x ∈ T | aux_sym_4519 c x = u} : Finset _) := by
    intro x hx y hy hxy
    exact aux_eq_lem_13830 c ((Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.symm)
      (Int.cast_injective hxy)
  rw [← Finset.card_image_of_injOn hinj]
  refine (card_le_degree_of_subset_roots fun r hr => ?_).trans
    ((natDegree_map_of_leadingCoeff_ne_zero φ hlc).le.trans hn)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨h_step_14262, hxu⟩ := Finset.mem_filter.1 hx
  rw [mem_roots hQ, IsRoot, eval_map]
  have h := hT x h_step_14262
  rw [hxu] at h
  exact h

private theorem mvpoly_poly_le_lem_12 {m D : ℕ} (p : Fin m → ℚ[X]) (hp : ∀ i, (p i).natDegree ≤ D)
    (f : MvPolynomial (Fin m) ℤ) : (MvPolynomial.aeval p f).natDegree ≤ f.totalDegree * D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (natDegree_mul_le).trans ?_
  rw [show (algebraMap ℤ ℚ[X] (f.coeff d)).natDegree = 0 by simp, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ d.support, (p i ^ d i).natDegree ≤ ∑ i ∈ d.support, d i * D :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hp i))
    _ = (d.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ f.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)

private theorem of_poly_lem_291 {m : ℕ} (F : (MvPolynomial (Fin m) ℤ)[X]) (p : Fin m → ℚ[X]) (b s t : ℚ) :
    (F.map (MvPolynomial.aeval p).toRingHom * C (C b)).evalEval s t =
      F.eval₂ (MvPolynomial.aeval fun i => (p i).eval s).toRingHom t * b := by
  have hφ : (evalRingHom s).comp (MvPolynomial.aeval p).toRingHom =
      (MvPolynomial.aeval fun i => (p i).eval s).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  simp only [evalEval, eval_mul, eval_C, eval_map]
  rw [← coe_evalRingHom, hom_eval₂, hφ]
  simp

private theorem exp_le_lem_100 {n : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J) : ((n : ℝ) + 1) * exp J ≤ exp (((n : ℝ) + 2) * J) := by
  have h₁ : (n : ℝ) + 1 ≤ exp (((n : ℝ) + 1) * J) := by
    have := add_one_le_exp (((n : ℝ) + 1) * J)
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  calc ((n : ℝ) + 1) * exp J ≤ exp (((n : ℝ) + 1) * J) * exp J := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
    _ = exp (((n : ℝ) + 2) * J) := by rw [← exp_add]; ring_nf

private theorem mvpoly_exp_le_lem_4 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (elim : AuxNs3896 G) (aux_sym_3472 : AuxNs6504 G) (k : ℕ) :
    ∀ (n : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (k + 1)) ℤ)) (T : Finset (Fin (k + 1) → ℤ)), k ≤ n → 1 ≤ J →
      0 ≤ h → (∀ f ∈ I, AuxNs302 n h f) → AuxNs397 I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ AuxNs434 I x) →
        polyExpFinsetDef G^[6 * k + 1] n J T := by
  induction k with
  | zero =>
    intro n J h I T _ aux_sym_5952 _ _ _ hT
    have h₁ : 1 ≤ G^[6 * 0 + 1] n := le_trans (by omega) (hG.aux_le_lem_2123 n)
    refine Or.inr ⟨fun _ => X, T, subset_rfl, Nat.le_mul_of_pos_left _ h₁, fun _ => by rw [natDegree_X]; exact h₁,
      fun x hx => ⟨x 0, ?_, fun i => ?_⟩⟩
    · exact ((hT x hx).1 0).trans (exp_le_exp.2 (le_mul_of_one_le_left (by linarith) (by exact_mod_cast h₁)))
    · rw [show i = 0 from Fin.ext (by have := i.isLt; omega), eval_X]
  | succ k ih =>
    intro n J h I T hk aux_sym_5952 hh aux_sym_2965 h_step_12496 hT
    rw [show 6 * (k + 1) + 1 = 6 * k + 7 by ring]
    obtain ⟨c, F, a, I', hc, ha, hlc, h_step_33338, h_step_55109, h_step_47425, hE⟩ := elim n (k + 1) h I hk hh aux_sym_2965 (aux_ne_zero_lem_11 h_step_12496)
    have h_step_22907 : AuxNs397 I' := of_mvpoly_lem_338 c h_step_12496 fun Ω _ _ u => (hE Ω u).2
    have aux_sym_6647 : ∀ x ∈ T, AuxNs434 I' (aux_sym_4519 c x) ∧
        F.eval₂ (MvPolynomial.aeval fun i => ((aux_sym_4519 c x i : ℤ) : ℚ)).toRingHom (x 0 : ℚ) = 0 := by
      intro x hx
      have hI : AuxNs434 I (Fin.cons (x 0 : ℚ) fun i => ((aux_sym_4519 c x i : ℤ) : ℚ) + (c i : ℚ) * (x 0 : ℚ) :
          Fin (k + 2) → ℚ) := by
        rw [aux_lem_13002]
        intro f hf
        rw [mvpoly_aeval_eq_lem_111, (hT x hx).2 f hf, Int.cast_zero]
      obtain ⟨h₁, h₂⟩ := (hE ℚ fun i => ((aux_sym_4519 c x i : ℤ) : ℚ)).1 _ hI
      refine ⟨fun f hf => ?_, h₂⟩
      have h₃ := h₁ f hf
      rw [mvpoly_aeval_eq_lem_111] at h₃
      exact_mod_cast h₃
    have hT₁ : ∀ u ∈ T.image (aux_sym_4519 c), (∀ i, |(u i : ℝ)| ≤ exp (((n : ℝ) + 2) * J)) ∧ AuxNs434 I' u := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨fun i => ?_, (aux_sym_6647 x hx).1⟩
      have hb := (hT x hx).1
      have hci : (c i : ℝ) ≤ n := by exact_mod_cast hc i
      calc |((aux_sym_4519 c x i : ℤ) : ℝ)| ≤ |(x i.succ : ℝ)| + (c i : ℝ) * |(x 0 : ℝ)| := by
            simp only [aux_sym_4519, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, Nat.abs_cast]
        _ ≤ exp J + n * exp J := add_le_add (hb _) (mul_le_mul hci (hb 0) (abs_nonneg _) n.cast_nonneg)
        _ = ((n : ℝ) + 1) * exp J := by ring
        _ ≤ exp (((n : ℝ) + 2) * J) := exp_le_lem_100 aux_sym_5952
    have h_step_33525 : T.card ≤ n * (T.image (aux_sym_4519 c)).card :=
      card_le_of_mvpoly_poly_lem_4 c F a ha hlc h_step_33338 T fun x hx => (aux_sym_6647 x hx).2
    have hJ' : 1 ≤ ((n : ℝ) + 2) * J := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have IH := ih (G n) (((n : ℝ) + 2) * J) (G n * (1 + h)) I' (T.image (aux_sym_4519 c))
      (by have := hG.aux_sym_117 n; omega) hJ' (by positivity) h_step_47425 h_step_22907 hT₁
    set v := G^[6 * k + 1] (G n)
    set N := (n + 2) ^ 2 * v with hN
    have b₀ : n + 2 ≤ G^[6 * k + 2] n := hG.up (i := 1) (hG.aux_le_lem_2123 n) (by omega)
    have b₁ : v ≤ G^[6 * k + 2] n := le_rfl
    have aux_sym_8874 : n ≤ G^[6 * k + 2] n := hG.aux_sym_582 _ _
    have b₂ : (n + 2) ^ 2 ≤ G^[6 * k + 3] n := by rw [sq]; exact hG.aux_sym_351 b₀ b₀
    have b₃ : N ≤ G^[6 * k + 4] n := hG.aux_sym_351 b₂ (hG.up b₁ (by omega))
    have b₄ : G N ≤ G^[6 * k + 5] n := hG.aux_le_lem_6 b₃
    have h_step_42786 : v * G N ≤ G^[6 * k + 6] n := hG.aux_sym_351 (hG.up b₁ (by omega)) b₄
    have b₆ : n * v * G N ≤ G^[6 * k + 7] n := by
      rw [mul_assoc]; exact hG.aux_sym_351 (hG.up aux_sym_8874 (by omega)) h_step_42786
    have h_step_55852 : G N * v * (n + 2) ≤ G^[6 * k + 7] n := by
      rw [mul_comm (G N) v]; exact hG.aux_sym_351 h_step_42786 (hG.up b₀ (by omega))
    have b₈ : v * G N + G N ≤ G^[6 * k + 7] n := hG.aux_sym_266 h_step_42786 (hG.up b₄ (by omega))
    have h_step_37077 : n * v ≤ G^[6 * k + 7] n := hG.up (hG.aux_sym_351 aux_sym_8874 b₁) (by omega)
    have hv₁ : 1 ≤ v := le_trans (by omega) b₀
    have hnN : n * v ≤ N := Nat.mul_le_mul_right _ (by nlinarith)
    rcases IH with h_step_44751 | ⟨p', T₁', hsub, h_step_24792, h_step_13311, h_step_12140⟩
    · left
      have h_step_49339 : (n + 2) * (n + 1) ≤ G n :=
        calc (n + 2) * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
          _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ G n := hG.2 n
      have h_step_14366 : ((n : ℝ) + 2) * (n + 1) ≤ G n := by exact_mod_cast h_step_49339
      have aux_sym_4200 : ((n : ℝ) + 2) * J / ((G n : ℝ) + 1) ≤ J / (n + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (T.card : ℝ) ≤ n * (T.image (aux_sym_4519 c)).card := by exact_mod_cast h_step_33525
        _ ≤ n * (v * exp (((n : ℝ) + 2) * J / ((G n : ℝ) + 1))) := mul_le_mul_of_nonneg_left h_step_44751 n.cast_nonneg
        _ ≤ n * (v * exp (J / (n + 1))) := by gcongr
        _ = ((n * v : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
        _ ≤ G^[6 * k + 7] n * exp (J / (n + 1)) := by gcongr
    · choose! sf aux_sym_9274 using h_step_12140
      classical
      set J₂ : ℝ := v * (((n : ℝ) + 2) * J) with h_step_18401
      let T₂ := T.filter fun x => aux_sym_4519 c x ∈ T₁'
      let emb : (Fin (k + 2) → ℤ) → Fin 2 → ℤ := fun x => ![sf (aux_sym_4519 c x), x 0]
      have h_step_13798 : Set.InjOn emb T₂ := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        have h₀ : sf (aux_sym_4519 c x) = sf (aux_sym_4519 c y) := congr_fun hxy 0
        have h₁ : x 0 = y 0 := congr_fun hxy 1
        refine aux_eq_lem_13830 c (funext fun i => ?_) h₁
        have hi : ((aux_sym_4519 c x i : ℤ) : ℚ) = ((aux_sym_4519 c y i : ℤ) : ℚ) :=
          calc ((aux_sym_4519 c x i : ℤ) : ℚ) = (p' i).eval (sf (aux_sym_4519 c x) : ℚ) := ((aux_sym_9274 _ hx').2 i).symm
            _ = (p' i).eval (sf (aux_sym_4519 c y) : ℚ) := by rw [h₀]
            _ = _ := (aux_sym_9274 _ hy').2 i
        exact_mod_cast hi
      have h_step_27056 : T₁'.card ≤ T₂.card := by
        refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_image_le (s := T₂) (f := aux_sym_4519 c))
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hsub hu)
        exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hu⟩, rfl⟩
      have h_step_14796 : (T₂.image emb).card = T₂.card := Finset.card_image_of_injOn h_step_13798
      have h_step_55692 : T.card ≤ n * v * (T₂.image emb).card :=
        calc T.card ≤ n * (T.image (aux_sym_4519 c)).card := h_step_33525
          _ ≤ n * (v * T₁'.card) := Nat.mul_le_mul_left _ h_step_24792
          _ ≤ n * (v * (T₂.image emb).card) := by rw [h_step_14796]; gcongr
          _ = n * v * (T₂.image emb).card := by ring
      let φ : MvPolynomial (Fin (k + 1)) ℤ →+* ℚ[X] := (MvPolynomial.aeval p').toRingHom
      have hφa : φ (MvPolynomial.C a) = C (a : ℚ) := by simp [φ]
      have h_step_29908 : φ F.leadingCoeff ≠ 0 := by rw [hlc, hφa]; simp [ha]
      have hmonic : (F.map φ * C (C ((a : ℚ)⁻¹))).Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_leadingCoeff_ne_zero φ h_step_29908, hlc, hφa,
          ← C_mul, mul_inv_cancel₀ (by exact_mod_cast ha), C_1]
      have h_step_38688 : AuxNs3019.AuxNs6255.auxDef_682 (F.map φ * C (C ((a : ℚ)⁻¹))) N := by
        refine ⟨?_, fun j => ?_⟩
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_C, add_zero]
          exact natDegree_map_le.trans (h_step_33338.trans (le_trans (Nat.le_mul_of_pos_right _ hv₁) hnN))
        · rw [coeff_mul_C, coeff_map]
          refine natDegree_mul_le.trans ?_
          rw [natDegree_C, add_zero]
          exact (mvpoly_poly_le_lem_12 p' h_step_13311 (F.coeff j)).trans
            ((Nat.mul_le_mul_right _ (h_step_55109 j).1).trans hnN)
      have h_step_29860 : J ≤ J₂ := by
        have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv₁
        rw [h_step_18401]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have h_step_54293 : auxDef_10876 (F.map φ * C (C ((a : ℚ)⁻¹))) J₂ (T₂.image emb) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨h_step_14262, hxs⟩ := Finset.mem_filter.1 hx
        refine ⟨Fin.forall_fin_two.2 ⟨(aux_sym_9274 _ hxs).1, ((hT x h_step_14262).1 0).trans (exp_le_exp.2 h_step_29860)⟩, ?_⟩
        show (F.map (MvPolynomial.aeval p').toRingHom * C (C ((a : ℚ)⁻¹))).evalEval (sf (aux_sym_4519 c x) : ℚ)
          (x 0 : ℚ) = 0
        rw [of_poly_lem_291, show (fun i => (p' i).eval (sf (aux_sym_4519 c x) : ℚ)) = fun i => ((aux_sym_4519 c x i : ℤ) : ℚ)
          from funext (aux_sym_9274 _ hxs).2, (aux_sym_6647 x h_step_14262).2, zero_mul]
      rcases aux_sym_3472 N J₂ _ _ (aux_sym_5952.trans h_step_29860) hmonic h_step_38688 h_step_54293 with h_step_39803 | ⟨q, h_step_4708, h_step_35157, h_step_4194, h_step_34265, h_step_31315⟩
      · left
        have aux_sym_4200 : J₂ / ((N : ℝ) + 1) ≤ J / (n + 1) := by
          have hN' : (N : ℝ) = ((n : ℝ) + 2) ^ 2 * v := by rw [hN]; push_cast; ring
          rw [div_le_div_iff₀ (by positivity) (by positivity), hN', h_step_18401]
          have : 0 ≤ J * v * ((n : ℝ) + 2) := by positivity
          nlinarith
        calc (T.card : ℝ) ≤ ((n * v : ℕ) : ℝ) * (T₂.image emb).card := by exact_mod_cast h_step_55692
          _ ≤ ((n * v : ℕ) : ℝ) * (G N * exp (J₂ / (N + 1))) := by gcongr
          _ ≤ ((n * v : ℕ) : ℝ) * (G N * exp (J / (n + 1))) := by gcongr
          _ = ((n * v * G N : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
          _ ≤ G^[6 * k + 7] n * exp (J / (n + 1)) := by gcongr
      · right
        choose! aux_sym_8801 hrf using h_step_31315
        let h_step_29162 := T₂.filter fun x => emb x ∈ h_step_4708
        let p : Fin (k + 2) → ℚ[X] := Fin.cons (q 1) fun i => (p' i).comp (q 0) + C (c i : ℚ) * q 1
        refine ⟨p, h_step_29162, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, fun i => ?_, fun x hx => ?_⟩
        · have h₄ : h_step_4708.card ≤ h_step_29162.card := by
            refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_image_le (s := h_step_29162) (f := emb))
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (h_step_35157 hz)
            exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hz⟩, rfl⟩
          calc T.card ≤ n * v * (T₂.image emb).card := h_step_55692
            _ ≤ n * v * (G N * h_step_4708.card) := Nat.mul_le_mul_left _ h_step_4194
            _ ≤ n * v * (G N * h_step_29162.card) := by gcongr
            _ = n * v * G N * h_step_29162.card := by ring
            _ ≤ G^[6 * k + 7] n * h_step_29162.card := Nat.mul_le_mul_right _ b₆
        · refine Fin.cases ((h_step_34265 1).trans (hG.up b₄ (by omega))) (fun i => ?_) i
          show ((p' i).comp (q 0) + C (c i : ℚ) * q 1).natDegree ≤ _
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_comp_le.trans ((Nat.mul_le_mul (h_step_13311 i) (h_step_34265 0)).trans
              (le_trans (Nat.le_add_right _ _) b₈))
          · exact (natDegree_C_mul_le _ _).trans ((h_step_34265 1).trans (le_trans (Nat.le_add_left _ _) b₈))
        · obtain ⟨hx₂, hxq⟩ := Finset.mem_filter.1 hx
          obtain ⟨h_step_14262, hxs⟩ := Finset.mem_filter.1 hx₂
          obtain ⟨hr₁, hr₂⟩ := hrf _ hxq
          refine ⟨aux_sym_8801 (emb x), hr₁.trans (exp_le_exp.2 ?_), fun i => ?_⟩
          · have hb : ((G N * v * (n + 2) : ℕ) : ℝ) ≤ G^[6 * k + 7] n := by exact_mod_cast h_step_55852
            calc (G N : ℝ) * J₂ = ((G N * v * (n + 2) : ℕ) : ℝ) * J := by rw [h_step_18401]; push_cast; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hb (by linarith)
          · have h₀ : (q 0).eval (aux_sym_8801 (emb x) : ℚ) = (sf (aux_sym_4519 c x) : ℚ) := hr₂ 0
            have h₁ : (q 1).eval (aux_sym_8801 (emb x) : ℚ) = (x 0 : ℚ) := hr₂ 1
            refine Fin.cases h₁ (fun j => ?_) i
            simp only [p, Fin.cons_succ, eval_add, eval_comp, eval_mul, eval_C, h₀, h₁, (aux_sym_9274 _ hxs).2 j]
            simp [aux_sym_4519]

theorem aux_lem_11459 (G G' : ℕ → ℕ) (hG : aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G') (elim : AuxNs3896 G) (aux_sym_3472 : AuxNs6504 G) :
    mvpolyExpFinsetDef_2 G' := by
  intro n m J h I T hm aux_sym_5952 hh aux_sym_2965 h_step_12496 hT
  refine of_finset_lem_52 (by linarith) ?_ (mvpoly_exp_le_lem_4 hG.1 elim aux_sym_3472 m n J h I T hm aux_sym_5952 hh aux_sym_2965 h_step_12496 hT)
  have h₁ : 6 * m + 1 ≤ G^[99] n := by
    have h₂ : (n + 2) ^ 2 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₃ := hG.1.2 n
    have h₄ : G n ≤ G^[99] n := hG.1.up (i := 1) le_rfl (by omega)
    have h₅ : 6 * m + 1 ≤ (n + 2) ^ 2 := by nlinarith [two_mul_le_add_sq n 1]
    omega
  exact (hG.1.aux_sym_3857 h₁ le_rfl).trans (hG.2 n)

end AuxNs3019.AuxNs3895
