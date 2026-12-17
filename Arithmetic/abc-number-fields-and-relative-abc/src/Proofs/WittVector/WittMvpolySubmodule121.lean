import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.General.AuxLeLemmas155
import Proofs.WittVector.WittMvpolyMatrix79

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def auxDef_2838 {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : aux_sym_384 fun _ : ι => n) :
    aux_sym_384 fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem aux_injective_lem_169 {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (auxDef_2838 n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [auxDef_2838, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem aux_eq_lem_12973 {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 (Finsupp.mapDomain (auxDef_2838 n f) a) = aux_sym_377 p 1 a := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem aux_le_lem_3207 (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : aux_sym_3628 p κ S) (r' : aux_sym_3628 p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (submoduleDef_52 p (fun _ : κ => n) K 1 a ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (submoduleDef_52 p (fun _ : κ' => n) K 1 a' ⊓ submoduleDef_45 p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := auxDef_2838 n f) (p := P) (aux_injective_lem_169 n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (auxDef_2838 n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, submoduleDef_52, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_step_17385 := h1 he
    simp only [Set.mem_ofPred_eq, aux_eq_lem_12973] at h_step_17385 ⊢
    exact ha.trans h_step_17385
  · simp only [SetLike.mem_coe, submoduleDef_45, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_step_1831 := h2 he
    simp only [Set.mem_ofPred_eq, aux_eq_lem_12973] at h_step_1831 ⊢
    exact h_step_1831.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [auxDef_2838, h])

section AuxNs4866
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem aux_le_lem_5885 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) (a b : ℝ) :
    submoduleDef_114 p K n w a * submoduleDef_114 p K n w b ≤ submoduleDef_114 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (aux_sym_9614 p K n η S w).2.2.1 a b _ _ hy hz

private theorem mem_of_submodule_lem_92 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * submoduleDef_114 p K n w a)
    (hz : z ∈ submoduleDef_114 p K n w b) : z * y ∈ M * submoduleDef_114 p K n w (a + b) := by
  have h1 : z * y ∈ submoduleDef_114 p K n w b * (M * submoduleDef_114 p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : submoduleDef_114 p K n w b * submoduleDef_114 p K n w a ≤ submoduleDef_114 p K n w (a + b) := by
    rw [add_comm a b]
    exact aux_le_lem_5885 aux_sym_9614 w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem le_of_witt_submodule_lem_2 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * submoduleDef_114 p K n w a ≤ M' * submoduleDef_114 p K n w b :=
  mul_le_mul' hM ((aux_sym_9614 p K n η S w).1 hab)

private theorem of_witt_lem_48 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c' a := by
  intro j hj
  refine (aux_sym_9614 p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem witt_alg_hom_lem_5 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) (b : WittVector p K) :
    AuxNs1362 p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (aux_sym_9614 p K n η S w).2.1

private theorem of_witt_lem_43 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : AuxNs1362 p K n w c a) (e : ℕ) :
    AuxNs1362 p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := aux_sym_9614 p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem of_witt_mvpoly_lem (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, AuxNs1362 p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    AuxNs1362 p K n w (d * c : ℕ) (wittMvpolyRingHomDef p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, aux_sym_1264, hmul, -⟩ := aux_sym_9614 p K n η S w
  have aux_sym_6647 : AuxNs1362 p K n w (d * c : ℕ) 0 :=
    of_witt_lem_48 aux_sym_9614 w (by positivity) (by simpa using hint 0)
  rw [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (AuxNs1362 p K n w (d * c : ℕ)) (fun a b ha hb => (aux_sym_1264 _ a b ha hb).1)
    aux_sym_6647 fun s hs => ?_
  have key : ∀ t : Finset ι, AuxNs1362 p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (of_witt_lem_43 aux_sym_9614 w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using witt_alg_hom_lem_5 aux_sym_9614 w (f.coeff s)) (key s.support)
  refine of_witt_lem_48 aux_sym_9614 w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end AuxNs4866

omit [Fact p.Prime] in
private theorem mvpoly_le_lem_121 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem sum_le_lem_382 {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) : 2 * ∑ a, aux_sym_8248 p I a ≤ index p m Γ I := by
  simp only [aux_sym_8248, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem coeff_sum_mem_lem {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)) (P : AuxStruct4 S fun _ : ι => m + 1)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem aux_le_lem_7009 (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_7858 : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem aux_sym_8236 {q θ t k a b u i s : ℕ} (hq : 0 < q) (aux_sym_3163 : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q aux_sym_3163
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem aux_lem_32374 : auxDef_3372 := by
  intro aux_sym_9614 hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk aux_sym_3163
    hρ hQ hxv hg aux_sym_8976 h_step_26621 hI hA
  have aux_sym_2439 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have h_step_14299 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast aux_sym_2439
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    coeff_sum_mem_lem]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, aux_sym_1264, hmul, h_step_19430⟩ := aux_sym_9614 p K (m + 1) η S w
  have hτ : ∀ i, AuxNs1362 p K (m + 1) w ((k * c + c : ℕ) : ℝ) (aux_sym_10816 p ρ x v A i) := by
    intro i
    unfold aux_sym_10816
    refine Finset.sum_induction _ (AuxNs1362 p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (aux_sym_1264 _ a b ha hb).1)
      (of_witt_lem_48 aux_sym_9614 w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (of_witt_mvpoly_lem aux_sym_9614 w x (fun l => (hxv l).1) _
      ((mvpoly_le_lem_121 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have h_step_53149 := sum_le_lem_382 (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => aux_sym_8248 p I a)
  have h_step_46573 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have h_step_27145 : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := aux_le_lem_7009 c k
  have h_step_51891 : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_step_27145
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨aux_sym_8118, aux_sym_3777⟩ := hU
  have h_step_22528 : U ≤ k * p ^ m := by omega
  have h_step_33233 : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ h_step_14299]
    exact_mod_cast h_step_22528
  have h_step_25020 : e ∈ submoduleDef_114 p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (aux_le_lem_5885 aux_sym_9614 w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (h_step_19430 _ _ _ _ hτ)
  have h_step_36136 : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left h_step_33233 (by positivity)
  rcases aux_sym_8236 aux_sym_2439 aux_sym_3163 aux_sym_8118 hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have h_step_985 : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg h_step_985
    have aux_sym_7719 : e ∈ submoduleDef_112 p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (wittMvpolyRingHomDef p K x (ρ i.1)) fun a => ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l a) *
        submoduleDef_114 p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have h_step_55855 : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ h_step_14299, one_mul]
        exact_mod_cast h1
      have hle : wittMvpolyMatrixDef_9 p m ρ x v A U ≤ submoduleDef_112 p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (wittMvpolyRingHomDef p K x (ρ i.1)) fun a =>
            ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold wittMvpolyMatrixDef_9 submoduleDef_112
        exact aux_le_lem_3207 K (m + 1) _ hinj (aux_sym_10816 p ρ x v A) _
          (fun i => by simp [aux_sym_10816]) h_step_55855 h_step_33233
      exact le_of_witt_submodule_lem_2 aux_sym_9614 w hle le_rfl he
    have := mem_of_submodule_lem_92 aux_sym_9614 w _ aux_sym_7719 hc
    refine le_of_witt_submodule_lem_2 aux_sym_9614 w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := h_step_26621 I' h3 h2
    have := mem_of_submodule_lem_92 aux_sym_9614 w _ hc h_step_25020
    rw [mul_comm e] at this
    refine le_of_witt_submodule_lem_2 aux_sym_9614 w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact aux_le_lem_3207 K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := aux_sym_8976 I' h3
    have := mem_of_submodule_lem_92 aux_sym_9614 w _ hc h_step_25020
    rw [mul_comm e] at this
    exact le_of_witt_submodule_lem_2 aux_sym_9614 w le_sup_left (by linarith) this

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs1468

theorem sum_eq_lem_609 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : aux_sym_87 dep) :
    ∑ l, aux_sym_8248 p b l = Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) b := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem sum_le_lem_417 {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : aux_sym_87 fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, aux_sym_8248 p I l ≤ index p m Γ I := by
  rw [sum_eq_lem_609]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem of_sum_lem_6 {s r : ℕ} {φ : Type} (P : aux_sym_3711 s r φ) {p m W T θ g : ℕ}
    (hnum : P.AuxNs4519 W T θ g)
    (I : aux_sym_87 fun _ : Fin (s + r) => m + 1) (hN : ∑ k, aux_sym_8248 p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.AuxNs3129 p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold aux_sym_3711.AuxNs3129
  by_cases h1 : ∃ k, T * p ^ m ≤ aux_sym_8248 p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val,
      aux_sym_8248 p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have h_step_47652 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← h_step_47652, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, aux_sym_8248 p I k + ∑ k ∈ U, aux_sym_8248 p I k = ∑ k, aux_sym_8248 p I k := by
    rw [h_step_47652, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (aux_sym_8248 p I k : ℤ)) with h_step_47152
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (aux_sym_8248 p I k : ℤ) := by
    rw [h_step_47152, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have h_step_1948 : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, aux_sym_8248 p I k : ℕ) : ℤ) + ((∑ k ∈ U, aux_sym_8248 p I k : ℕ) : ℤ) =
        ((∑ k, aux_sym_8248 p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, aux_sym_8248 p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have aux_sym_7858 : ((∑ k, aux_sym_8248 p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by
      push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
      push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 aux_sym_7858
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * aux_sym_8248 p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k,
          (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (aux_sym_8248 p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have aux_sym_8976 : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (aux_sym_8248 p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (aux_sym_8248 p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (aux_sym_8248 p I k : ℤ)) := by
          rw [h_step_47152, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (aux_sym_8248 p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have aux_sym_2439 : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left h_step_1948 ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) aux_sym_2439
  zify
  push_cast at hG' hsum aux_sym_8976 ⊢
  rw [hsum]
  linarith

theorem sum_le_lem_104 {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = auxDef_6542 m D n) (hθ : θ' ≤ auxDef_1690 m D n) (I : aux_sym_87 fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, aux_sym_8248 p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, auxDef_6542, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : auxDef_1690 m D n = Γ * (E + 1) := by rw [auxDef_1690, hΓ]
      omega
    have h_step_55945 : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, auxDef_6542]
    rw [hG]
    refine h0.trans ?_
    rw [h_step_55945]
    nlinarith
  have h1 := sum_le_lem_417 (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, aux_sym_8248 p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, aux_sym_8248 p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem aux_le_lem_7735 {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2)
      (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end AuxNs1468

open AuxNs1468 in
theorem aux_lem_26514 : AuxNs1468 := by
  intro aux_sym_9614 h_step_15425 h_step_16159 h_step_15989 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk
      h_step_12634 I hI
  have hjs : P.j₁ ≤ s := hC.aux_sym_9480.2.1
  obtain ⟨M, -, h_step_35176, h_step_36009⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have h_step_49335 : P.aux_sym_900 z P.j₁ * M = 1 := h_step_35176
  have h_step_40169 : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, auxDef_6542]; omega
  obtain ⟨aux_sym_2850, h_step_22929, aux_sym_398⟩ := h_step_15425 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have h_step_45126 : (shift p m z.x Q).coeff I = (aux_sym_6637 p m z.x (P.aux_sym_900 z P.j₁ * M) Q).coeff I := by
    rw [h_step_49335, h_step_16159]
  rw [h_step_45126, (aux_sym_398 S M I).1 _ z.x (P.aux_sym_900 z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : aux_sym_2850 I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := h_step_22929 I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (aux_sym_6637 p m z.x (P.aux_sym_900 z P.j₁) Q).coeff I' ∈ 𝔅 :=
    h_step_12634 ⟨I', hI', of_sum_lem_6 P hC.aux_sym_9480 I' (sum_le_lem_104 hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have h_step_48946 : ∑ l, aux_sym_8248 p I l ≤ (θ' + 1) * p ^ m := by
    have := sum_le_lem_417 (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : aux_sym_2850 I' I ∈ submoduleDef_45 p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine h_step_15989 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (aux_sym_2850 I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, h_step_50472, -⟩ := h_step_22929 I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [h_step_50472] using h_step_48946
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (aux_sym_2850 I' I) ∈
      submoduleDef_114 p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (aux_sym_9614 p K (m + 1) η S w).2.2.2.2.2.2.2 _
      (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => h_step_36009 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast aux_le_lem_7735 (by omega)
  exact Submodule.mul_mem_mul hmem ((aux_sym_9614 p K (m + 1) η S w).1 hle hJ2)

end aux_sym_5167.AuxNs1036

end
