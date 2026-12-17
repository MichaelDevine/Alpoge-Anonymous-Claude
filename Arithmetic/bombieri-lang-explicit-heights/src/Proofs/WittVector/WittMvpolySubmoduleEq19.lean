import Proofs.MvPolynomial.MvpolySubmoduleAlgHom8

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace WittMvpolyNs19

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem aux_eq_lem_7671 {ω ω' : ι → ℝ} {a : aux_sym_87 dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    aux_sym_377 p ω a = aux_sym_377 p ω' a := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v aux_sym_6589 => by rw [h v aux_sym_6589]

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1787 (a : aux_sym_87 dep) : aux_sym_377 p (0 : ι → ℝ) a = 0 := by
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]

theorem aux_mem_lem_1568 {K : Type} [Field K] (ω : ι → ℝ) (a : aux_sym_87 dep) {γ : ℝ} (h : aux_sym_377 p ω a ≤ γ) :
    (monomial a (1 : K) : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem aux_lem_17059 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep}
    (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h
end deg

def auxDef_1973 {r m : ℕ} (w : aux_sym_384 (auxDef_994 r m)) : aux_sym_384 (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = AuxStruct24.aux_sym_3389 then 1 else 0, w.1.2), w.2⟩

theorem finsupp_eq_lem_160 (p : ℕ) {r m : ℕ} (A : aux_sym_87 (auxDef_994 r m)) :
    aux_sym_377 p (1 : Fin 7 → ℝ) (Finsupp.mapDomain auxDef_1973 A) = aux_sym_377 p (1 : AuxStruct24 r → ℝ) A := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 aux_sym_1112; exact add_smul _ _ _

def aux_sym_10280 (p r m : ℕ) : aux_sym_87 (auxDef_994 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (auxDef_8755 (AuxStruct24.u v j)) ((ex r j - 1) * p ^ m)

theorem aux_iff_lem_511 {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (auxDef_8755 (m := m) (AuxStruct24.u v' j') : aux_sym_384 (auxDef_994 r m)) = auxDef_8755 (AuxStruct24.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : aux_sym_384 (auxDef_994 r m) => w.1.1) h
    simpa [auxDef_8755] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem aux_eq_lem_8973 (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    aux_sym_10280 p r m (auxDef_8755 (AuxStruct24.u v j)) = (ex r j - 1) * p ^ m := by
  simp [aux_sym_10280, Finsupp.finsetSum_apply, Finsupp.single_apply, aux_iff_lem_511, ite_and]

theorem aux_eq_zero_lem_1932 (p : ℕ) {r m : ℕ} (w : aux_sym_384 (auxDef_994 r m)) (hw : ∀ v j, auxDef_8755 (AuxStruct24.u v j) ≠ w) :
    aux_sym_10280 p r m w = 0 := by
  simp [aux_sym_10280, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem of_prime_lem_120 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    aux_sym_2528 p (auxDef_994 r m) K (map (Int.castRingHom K) (aux_sym_5421 r)) = monomial (aux_sym_10280 p r m) 1 := by
  simp only [aux_sym_10280, monomial_sum_one, ← X_pow_eq_monomial, aux_sym_5421, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [aux_sym_2528, aeval_X, aux_sym_3790, WittVector.coeff_mk, auxDef_994, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end WittMvpolyNs19

open WittMvpolyNs19 in
theorem aux_lem_20147 : submodulePrimeDef := by
  intro hR h_step_54327 p _ r s l m k Q hr hl hk h_step_8187 h_step_31257 aux_sym_5944
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_step_54327 p r m hr
  set D1 : ℝ := ((2 * aux_sym_4230 m * (l + s) : ℕ) : ℝ) with hD1
  set aux_sym_4746 : ℕ := aux_sym_4230 m * (l - (2 * s + 1)) with h_step_9019
  have aux_sym_4352 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h_step_54981 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h_step_6129 : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have h_step_41509 : (aux_sym_4746 : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show aux_sym_4746 ≤ 2 * aux_sym_4230 m * (l + s) by
      calc aux_sym_4746 ≤ aux_sym_4230 m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * aux_sym_4230 m * (l + s) := by ring)
  have h_step_54400 : ((auxDef_13374 r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [auxDef_13374]; push_cast; ring
  have h_step_3248 : ((auxDef_13374 r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * aux_sym_4230 m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have aux_sym_6640 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold auxDef_13374
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold aux_sym_4230; positivity)) (by omega))
  have aux_sym_918 : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have h_step_16192 : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have aux_sym_3753 : ∀ l' : AuxStruct24 r, (0 : ℝ) ≤ (1 : AuxStruct24 r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : aux_sym_87 (auxDef_994 r m), (∀ w ∈ b.support, w.1.1 ∉ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r))) →
      auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (AuxStruct24.aux_decl_275 : AuxStruct24 r) ≠ AuxStruct24.aux_sym_3389 := by simp [AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389]
  have key : ∀ a ∈ (aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q).support,
      auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial a 1) ∈
        (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {auxDef_8307 p _ r m AuxStruct24.aux_sym_18 ^ aux_sym_4746} ⊔
          submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k) * submoduleDef_45 p (auxDef_994 r m) _ 1 (auxDef_13374 r s l m) := by
    intro a ha
    obtain ⟨hs1, aux_sym_4074⟩ := h5 _ _ Q hD0 h_step_8187 h_step_31257
    have h_step_51639 := aux_sym_6919.1 hs1 a ha
    have h_step_32913 := aux_sym_6919.1 aux_sym_4074 a ha
    rw [hx] at h_step_51639
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r))) := ⟨_, rfl⟩
    obtain ⟨R, h_step_40938⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r))) := ⟨_, rfl⟩
    have h_step_21996 : A + R = a := by rw [hA, h_step_40938]; exact Finsupp.filter_pos_add_filter_neg a _
    have h_step_25396 : ∀ w ∈ A.support, w.1.1 ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have h_step_24540 : ∀ w ∈ R.support, w.1.1 ∉ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) := by
      intro w hw; rw [h_step_40938, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have h_step_1430 : aux_sym_377 p 1 A = aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) a := by
      rw [← h_step_21996, aux_lem_25787, aux_eq_lem_7671 (ω' := 0) (a := R) (fun w hw => by simp [aux_sym_5845, h_step_24540 w hw]),
        aux_eq_zero_lem_1787, add_zero]
      exact aux_eq_lem_7671 fun w hw => by simp [aux_sym_5845, h_step_25396 w hw]
    have aux_sym_3244 : aux_sym_377 p 1 a = aux_sym_377 p 1 A + aux_sym_377 p 1 R := by rw [← h_step_21996, aux_lem_25787]
    have h_step_17113 : 0 ≤ aux_sym_377 p 1 A := aux_le_lem_931 aux_sym_3753 A
    have h_step_40815 : 0 ≤ aux_sym_377 p 1 R := aux_le_lem_931 aux_sym_3753 R
    have h_step_8017 : aux_sym_377 p 1 A ≤ D1 := h_step_1430 ▸ h_step_32913
    have hsplit : auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial a 1) =
        auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, h_step_21996]
      rw [this, map_mul, hfix R h_step_24540]
    have h_step_11213 : auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) ∈
        submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (6 * r ^ 4 * aux_sym_377 p 1 A) :=
      h4 _ _ h_step_17113 (aux_mem_lem_1568 _ _ le_rfl)
    have h_step_22370 : ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 7 => m + 1) (auxDef_7047 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m)
        (monomial (Finsupp.mapDomain auxDef_1973 A) 1) = auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := h_step_25396 _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((auxDef_7047 p _ r m (auxDef_1973 w).1.1).coeff w.1.2) ^ A w = auxDef_696 p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have aux_sym_5848 : w = (⟨(AuxStruct24.aux_decl_275, w.1.2), w.2⟩ : aux_sym_384 (auxDef_994 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← aux_sym_5848] at e
          rw [e]
          simp only [auxDef_1973, hy, if_neg hab]
        · have aux_sym_5848 : w = (⟨(AuxStruct24.aux_sym_3389, w.1.2), w.2⟩ : aux_sym_384 (auxDef_994 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← aux_sym_5848] at e
          rw [e]
          simp only [auxDef_1973, hy, if_true]
      · intro b; simp
      · intro b m1 aux_sym_1112; exact pow_add _ _ _

    rcases aux_sym_5944 a ha with hz | hz
    ·
      have hmem : auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) ∈ submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k := by
        rw [← h_step_22370]
        unfold submoduleDef_98 aux_sym_8787
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain auxDef_1973 A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact aux_iff_lem_1923.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsupp_eq_lem_160, h_step_1430]; exact hz
        · refine aux_mem_lem_1568 _ _ ?_
          rw [finsupp_eq_lem_160]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (aux_mem_lem_1568 _ _ ?_)
      linarith
    ·
      obtain ⟨g, h_step_45057⟩ : ∃ g, g = aux_sym_2528 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (aux_sym_5421 r)) :=
        ⟨_, rfl⟩
      have hle : aux_sym_4746 • aux_sym_10280 p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, auxDef_8755 (AuxStruct24.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [aux_eq_lem_8973, h_step_40938, Finsupp.filter_apply, if_pos (by simp [auxDef_8755])]
          by_cases he : 2 ≤ ex r j
          · calc aux_sym_4746 * ((ex r j - 1) * p ^ m) = (ex r j - 1) * aux_sym_4746 * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [aux_eq_zero_lem_1932 p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - aux_sym_4746 • aux_sym_10280 p r m := ⟨_, rfl⟩
      have h_step_27261 : aux_sym_4746 • aux_sym_10280 p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have h_step_21346 : (monomial R (1 : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)) =
          g ^ aux_sym_4746 * monomial R' 1 := by
        rw [h_step_45057, of_prime_lem_120, monomial_pow, one_pow, monomial_mul, one_mul, h_step_27261]
      have aux_sym_2682 : aux_sym_377 p 1 R = aux_sym_4746 * aux_sym_377 p 1 (aux_sym_10280 p r m) + aux_sym_377 p 1 R' := by
        rw [← h_step_27261, aux_lem_25787]
        simp only [aux_sym_377, map_nsmul, nsmul_eq_mul]
      have h_step_12700 : 0 ≤ aux_sym_377 p 1 (aux_sym_10280 p r m) := aux_le_lem_931 aux_sym_3753 _
      have h_step_9685 : 0 ≤ aux_sym_377 p 1 R' := aux_le_lem_931 aux_sym_3753 _
      have h_step_3403 : auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_18 ∈ submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 1 := by
        have := mem_of_mvpoly_lem_114 (p := p) (dep := auxDef_994 r m) (K := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (AuxStruct24.aux_sym_18 : AuxStruct24 r))
        exact aux_sym_6919.2 fun b hb => by rw [aux_iff_lem_956.1 this b hb]; simp
      have hg : g ∈ submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (aux_sym_377 p 1 (aux_sym_10280 p r m)) := by
        rw [h_step_45057, of_prime_lem_120]; exact aux_mem_lem_1568 _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range aux_sym_4746, auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_18 ^ i * g ^ (aux_sym_4746 - 1 - i) :=
        ⟨_, rfl⟩
      have h_step_54523 : S * (auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_18 - g) = auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_18 ^ aux_sym_4746 - g ^ aux_sym_4746 := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have h_step_51373 : S ∈ submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (aux_sym_4746 + aux_sym_4746 * aux_sym_377 p 1 (aux_sym_10280 p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i aux_sym_4367 => ?_
        have hi' : i < aux_sym_4746 := Finset.mem_range.1 aux_sym_4367
        refine aux_lem_17059 ?_ (aux_sym_3570 (aux_mem_lem_1507 h_step_3403 i) (aux_mem_lem_1507 hg (aux_sym_4746 - 1 - i)))
        have e1 : (i : ℝ) ≤ aux_sym_4746 := by exact_mod_cast hi'.le
        have e2 : ((aux_sym_4746 - 1 - i : ℕ) : ℝ) ≤ aux_sym_4746 := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have aux_sym_7858 := mul_le_mul_of_nonneg_right e2 h_step_12700
        linarith
      have hrel : auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_18 - g ∈ submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k := by
        have := hR p r m k 6 aux_sym_6640
        have aux_sym_8197 : rel r 6 = X AuxStruct24.aux_sym_18 - aux_sym_5421 r := rfl
        rw [aux_sym_8197] at this
        simp only [map_sub, map_X] at this
        rw [h_step_45057]
        exact this
      have hc : auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) * monomial R' 1 ∈
          submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (6 * r ^ 4 * aux_sym_377 p 1 A + aux_sym_377 p 1 R') :=
        aux_sym_3570 h_step_11213 (aux_mem_lem_1568 _ _ le_rfl)
      have heq : auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial a 1) =
          auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_18 ^ aux_sym_4746 * (auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) * monomial R' 1) -
          (auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_18 - g) *
            (S * (auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, h_step_21346]
        linear_combination (auxDef_696 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m (monomial A 1) * monomial R' 1) * h_step_54523
      have aux_sym_4884 : 6 * (r : ℝ) ^ 4 * aux_sym_377 p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left h_step_8017 (by positivity)
      have aux_sym_6486 : (6 * (r : ℝ) ^ 4 - 1) * aux_sym_377 p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left h_step_8017 (by linarith)
      have aux_sym_10036 : 0 ≤ (aux_sym_4746 : ℝ) * aux_sym_377 p 1 (aux_sym_10280 p r m) := mul_nonneg (Nat.cast_nonneg _) h_step_12700
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (aux_lem_17059 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (aux_lem_17059 ?_ (aux_sym_3570 h_step_51373 hc)))
      · rw [h_step_54400]; nlinarith
      · rw [h_step_54400]; nlinarith
  rw [← h1 Q, (aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h_step_16576 : (monomial a ((aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q).coeff a) : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)) =
      (aux_decl_629 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_step_16576, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end aux_sym_5167.A
