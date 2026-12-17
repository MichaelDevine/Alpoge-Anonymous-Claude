import Proofs.MvPolynomial.MvpolyPolyMatrix251
import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.Matrix.MatrixDetTraceDefs5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs6331
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_4729.K MvPolynomial Matrix aux_sym_6671.aux_sym_7188.K aux_sym_6671.aux_sym_10665.P
open aux_sym_10665 (aux_sym_120 aux_sym_364)
open aux_sym_10278 (aux_sym_4509 AuxNs5727)
open aux_sym_10278.AuxNs5612 (aux_iff_lem_1079 aux_decl_416 aux_sym_7718 aux_eq_lem_1600)
theorem aux_sym_4681 {G Q : Type} [Group G] [MulAction G Q] [Finite Q] {S : Set G} (q₀ : Q) (tr : ∀ q, ∃ g ∈ Subgroup.closure S, g • q₀ = q)
    {P : ℕ → G → Prop} (p0 : ∀ n, P n 1) (p1 : ∀ n g s, P n g → s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S → P (n + 1) (s * g)) (q : Q) :
    ∃ g, P (Nat.card Q) g ∧ g • q₀ = q := by
  let A := fun n => {q | ∃ g, P n g ∧ g • q₀ = q}
  have st : ∀ n s, s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S → ∀ q ∈ A n, s • q ∈ A (n + 1) := by
    rintro n s h _ ⟨g, a, rfl⟩
    exact ⟨_, p1 n g s a h, mul_smul _ _ _⟩
  have aux_sym_1403 : ∀ n, A n ⊆ A (n + 1) := fun n q m => one_smul G q ▸ st n 1 (.inl rfl) q m
  have k : ∀ n, (∀ q, q ∈ A n) ∨ n ≤ (A n).ncard := fun n => by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases e : A (n + 1) ⊆ A n
      · refine .inl fun q => aux_sym_1403 n ?_
        obtain ⟨g, m, rfl⟩ := tr q
        induction m using Subgroup.closure_induction_left with
        | one => exact ⟨1, p0 n, rfl⟩
        | mul_left x a y _ b => exact mul_smul x y q₀ ▸ e (st n x (.inr (.inl a)) _ b)
        | inv_mul_cancel x a y _ b => exact mul_smul x⁻¹ y q₀ ▸ e (st n x⁻¹ (.inr (.inr (by rwa [inv_inv]))) _ b)
      · exact ih.imp (fun a q => aux_sym_1403 n (a q)) fun a => a.trans_lt (Set.ncard_lt_ncard ⟨aux_sym_1403 n, e⟩)
  exact (k _).elim (· q) fun a => (Set.eq_of_subset_of_ncard_le (Set.subset_univ (A (Nat.card Q))) (by rwa [Set.ncard_univ])).ge (Set.mem_univ q)
theorem aux_lem_3792 {n a b : ℕ} {s g : aux_sym_5527 n} (h : aux_sym_4990 a s) (k : aux_sym_4990 b g) : aux_sym_4990 (n * a * b) (s * g) := by
  have e : ∀ {X Y : Matrix (Fin n) (Fin n) ℤ} {a b : ℕ}, (∀ i j, |X i j| ≤ a) → (∀ i j, |Y i j| ≤ b) → ∀ i j, |(X * Y) i j| ≤ n * (a * b) :=
    fun u v i j => by
      rw [mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (u i l) (v l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp))
  refine fun i j => ⟨(e (fun i j => (h i j).1) (fun i j => (k i j).1) i j).trans_eq (by push_cast; ring), ?_⟩
  rw [_root_.mul_inv_rev]
  exact (e (fun i j => (k i j).2) (fun i j => (h i j).2) i j).trans_eq (by push_cast; ring)
section
variable {Q κ : Type} [Fintype Q] [Fintype κ] [DecidableEq κ] {v v' : Q → κ → ℂ}
def aux_sym_78 (v : Q → κ → ℂ) (a : κ → Fin (Fintype.card Q + 1)) : ℂ := ∏ q, (fun i => ((a i : ℕ) : ℂ)) ⬝ᵥ v q
theorem aux_lem_19808 {s : ℂ} (h : ∀ a, aux_sym_78 v' a = s * aux_sym_78 v a) (x : κ → ℂ) : ∏ q, x ⬝ᵥ v' q = s * ∏ q, x ⬝ᵥ v q := by
  have e : ∀ (v : Q → κ → ℂ) x, eval x (∏ q, aux_sym_10278.AuxNs3009.L (fun p => v p.1 p.2) q) = ∏ q, x ⬝ᵥ v q := fun v x => by
    simp only [map_prod, aux_sym_10278.AuxNs3009.eval_eq_of_complex_lem_11, dotProduct_comm x]; rfl
  have d : ∀ v : Q → κ → ℂ, (∏ q, aux_sym_10278.AuxNs3009.L (fun p => v p.1 p.2) q).IsHomogeneous (Fintype.card Q) := fun v => by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun q _ => aux_sym_10278.AuxNs3009.of_complex_lem_971 (fun p => v p.1 p.2) q
  have := congrArg (eval x) (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (Fintype.card Q + 1)).image Nat.cast)
    (fun i => by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((d v').sub ((d v).C_mul s)).totalDegree_le)) fun x m => by
      choose a a1 a2 using fun i => Finset.mem_image.1 (m i)
      rw [map_sub, map_mul, eval_C, e, e, ← funext a2]
      exact sub_eq_zero.2 (h fun i => ⟨a i, Finset.mem_range.1 (a1 i)⟩))
  rwa [map_sub, map_mul, eval_C, e, e, map_zero, sub_eq_zero] at this
omit [DecidableEq κ] in
theorem hyp (H : Submodule ℂ (κ → ℂ)) (h : ∀ x ∈ H, ∏ q, x ⬝ᵥ v q = 0) : ∃ q, ∀ x ∈ H, v q ⬝ᵥ x = 0 := by
  classical
  by_contra! n
  refine Subspace.biUnion_ne_univ_of_top_notMem (s := Finset.univ.image fun q => (LinearMap.ker (dotProductBilin ℂ ℂ (v q))).comap H.subtype)
    (fun m => ?_) (Set.eq_univ_of_forall fun x => ?_)
  · obtain ⟨q, -, e⟩ := Finset.mem_image.1 m
    obtain ⟨x, a, b⟩ := n q
    exact b (e.ge (Submodule.mem_top (x := ⟨x, a⟩)))
  · obtain ⟨q, a, b⟩ := Finset.prod_eq_zero_iff.1 (h x x.2)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ a)) ((dotProduct_comm _ _).trans b)
theorem aux_lem_6948 (h : ∀ q, v q ≠ 0) : aux_sym_78 v ≠ 0 := by
  intro e
  obtain ⟨q, a⟩ := hyp (v := v) ⊤ fun x _ => (aux_lem_19808 (v := v) (s := 0) (fun a => by rw [e, zero_mul]; rfl) x).trans (zero_mul _)
  exact h q (dotProduct_eq_zero _ fun x => a x trivial)
theorem complex_eq_lem_28 {s : ℂ} (h : ∀ a, aux_sym_78 v' a = s * aux_sym_78 v a) (s0 : s ≠ 0) (q' : Q) : ∃ q, ∃ c : ℂ, v q = c • v' q' := by
  obtain ⟨q, a⟩ := hyp (v := v) (LinearMap.ker (dotProductBilin ℂ ℂ (v' q'))) fun x m => (mul_eq_zero.1 ((aux_lem_19808 h x).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ q') ((dotProduct_comm _ _).trans m)))).resolve_left s0
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => dotProductBilin ℂ ℂ (v' q'))
    (K := dotProductBilin ℂ ℂ (v q)) fun x m => a x ((Submodule.mem_iInf _).1 m ()))
  exact ⟨q, c (), dotProduct_eq _ _ fun x => by simpa using (LinearMap.congr_fun e x).symm⟩
variable (Q κ) in
theorem complex_norm_ne_zero_lem_4 : ∃ c : ℝ, 0 < c ∧ ∀ v : Q → κ → ℂ, (∀ q, v q ≠ 0) → c * ∏ q, ‖v q‖ ≤ ‖aux_sym_78 v‖ := by
  obtain ⟨c, c0, h⟩ := (isCompact_univ_pi fun _ : Q => isCompact_sphere (0 : κ → ℂ) 1).exists_forall_le' (f := fun v => ‖aux_sym_78 v‖)
    (Continuous.norm (f := aux_sym_78) (by unfold aux_sym_78; fun_prop)).continuousOn fun v m => norm_pos_iff.2 (aux_lem_6948 fun q e => by simpa [e] using m q trivial)
  refine ⟨c, c0, fun v n => ?_⟩
  have := h (fun q => ((‖v q‖ : ℂ))⁻¹ • v q) fun q _ => by simp [norm_smul, n q]
  rw [show aux_sym_78 (fun q => ((‖v q‖ : ℂ))⁻¹ • v q) = (∏ q, (‖v q‖ : ℂ))⁻¹ • aux_sym_78 v from funext fun a => by
    simp [aux_sym_78, Finset.prod_mul_distrib], norm_smul, norm_inv, norm_prod, ← div_eq_inv_mul,
    le_div_iff₀ (Finset.prod_pos fun q _ => by simp [n q])] at this
  simpa using this
theorem of_complex_card_lem_6 {R : ℕ} (b : aux_sym_6058 R) (l : Fintype.card Q ≤ R) (l' : Fintype.card κ ≤ R) (h : auxDef_6426 ℂ R v) (a) : aux_sym_1701 (A 9 R) (aux_sym_78 v a) := by
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card Q) 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨l'⟩
  have : ∀ i, aux_sym_2733 (aux_sym_10768 b) (a i) 0 := fun i => ⟨(Nat.lt_succ_iff.1 (a i).2).trans l⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 b) v 0 := ⟨h⟩
  exact K.aux_sym_13 (K := ℂ) (aux_sym_10768 b) 9 (b := ∏ q, ∑ i, ((a i : ℕ) : ℂ) * v q i) (by decide) ()
end

def auxDef_11857 : Prop := ∀ (D : AuxStruct54) M Z (γ : aux_sym_5527 D.n) y, aux_sym_6058 Z → D.n ≤ Z → γ ∈ D.aux_sym_5807 M → (∀ i j, |γ.1 i j| ≤ Z) → aux_sym_1951 D Z y → aux_sym_1951 D (A 1 Z) (aux_sym_47 γ y)
variable {D : AuxStruct54} {F : ℕ → ℕ} {Γ : Subgroup (aux_sym_5527 D.n)} {M B k r : ℕ} {u : aux_sym_3583 D.n ℝ → Fin r → ℂ}
theorem aux_lem_184 (L : Γ.relIndex (D.aux_sym_5807 M) ≠ 0) (l : Γ.relIndex (D.aux_sym_5807 M) ≤ k) (g : subgroupDef_26 D M B) (q : D.aux_sym_5807 M ⧸ Γ.subgroupOf (D.aux_sym_5807 M)) :
    ∃ γ : D.aux_sym_5807 M, aux_sym_4990 ((D.n * (B + 1) + 1) ^ k) γ.1 ∧ (γ : D.aux_sym_5807 M ⧸ Γ.subgroupOf (D.aux_sym_5807 M)) = q := by
  have := Subgroup.fintypeOfIndexNeZero L
  have o : ∀ a, 0 < a → aux_sym_4990 a (1 : aux_sym_5527 D.n) := fun a p i j => by
    simp only [inv_one, Units.val_one, one_apply, and_self]
    split_ifs <;> simp [Nat.one_le_cast.2 p]
  obtain ⟨γ, a, b⟩ := aux_sym_4681 (G := D.aux_sym_5807 M) (S := {γ | aux_sym_4990 B γ.1}) (P := fun n γ => aux_sym_4990 ((D.n * (B + 1) + 1) ^ n) γ.1) (↑(1 : D.aux_sym_5807 M))
    (fun q => ⟨q.out, by
      rw [← Subgroup.mem_map_iff_mem (D.aux_sym_5807 M).subtype_injective, MonoidHom.map_closure]
      exact Subgroup.closure_mono (fun γ m => by exact ⟨⟨γ, m.1⟩, m.2, rfl⟩) (g.1 q.out.2), by simp⟩) (fun n => o _ (by positivity))
    (fun n γ s a h => aux_lem_1353 (aux_lem_3792 (a := B + 1) (by
      rcases h with rfl | h | h
      exacts [o _ B.succ_pos, aux_lem_1353 h B.le_succ, aux_lem_1353 (fun i j => (h i j).symm) B.le_succ]) a)
        (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.le_succ _))) q
  exact ⟨γ, aux_lem_1353 a (Nat.pow_le_pow_right (Nat.succ_pos _) l), by simpa using b⟩
theorem aux_decl_34 (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_3558 : complexNormDef_24) (aux_sym_7193 : auxDef_11857) (g : AuxStruct114 F) (sd : aux_sym_2788 D B) (v : AuxNs34 M B) (ge : subgroupDef_26 D M (F B)) (l : Γ ≤ D.aux_sym_5807 M)
    (S : AuxNs4464 F D B Γ k u) : ∃ (w r : ℕ) (z : _ → Fin r → ℂ), aux_sym_4890 D M w z ∧ w ≤ F^[4] B ∧ r ≤ F^[4] B ∧ Val F^[9] D B z := by
  obtain ⟨⟨L, sz, va⟩, ⟨aux_sym_4243, h_step_15031⟩, g2⟩ := S
  obtain ⟨u0, aux_sym_2926⟩ := aux_sym_3558 D k _ u h_step_15031
  have aux_sym_3872 := aux_sym_6529.AuxNs5161.aux_sym_5190 (D := D) v.1 v.2.1
  have i0 := mt (Subgroup.relIndex_eq_zero_of_le_right (H := Γ) aux_sym_3872.1) L.2.1.ne'
  have aux_sym_7635 := (Subgroup.relIndex_le_of_le_right aux_sym_3872.1 L.2.1.ne').trans L.2.2
  have _ := Subgroup.fintypeOfIndexNeZero i0
  choose ρ r1 r2 using aux_lem_184 i0 aux_sym_7635 ge
  replace aux_sym_7635 := Nat.card_eq_fintype_card.ge.trans aux_sym_7635
  have aux_sym_1524 := fun γ : D.aux_sym_5807 M => aux_decl_416 (aux_sym_3872.1 γ.2)
  have J := fun (γ : D.aux_sym_5807 M) y m n => pow_ne_zero n (aux_sym_8275 cn (aux_sym_1524 γ) (y := y) m).1
  obtain ⟨V, hV⟩ : ∃ V : _ → _ → Fin r → ℂ, V = fun y q i => aux_sym_120 D ((ρ q)⁻¹ : D.aux_sym_5807 M) k (u · i) y := ⟨_, rfl⟩
  have aux_sym_9435 : ∀ y q, V y q = (D.aux_sym_9256 (aux_sym_364 D ((ρ q)⁻¹ : D.aux_sym_5807 M)) y ^ k)⁻¹ • u (aux_sym_47 ((ρ q)⁻¹ : D.aux_sym_5807 M) y) := fun y q =>
    hV ▸ funext fun i => div_eq_inv_mul _ _
  have aux_sym_1489 : ∀ y ∈ D.X, ∀ q, V y q ≠ 0 := fun y m q => aux_sym_9435 y q ▸ smul_ne_zero (inv_ne_zero (J _ y m k)) (u0 _ (aux_sym_9938 (aux_sym_1524 _) m))
  have aux_sym_5670 : ∀ γ : D.aux_sym_5807 M, ∀ y ∈ D.X, ∀ q, V (aux_sym_47 γ y) q = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k • V y (γ⁻¹ • q) := fun γ y m q => funext fun i => by
    have h : (ρ (γ⁻¹ • q))⁻¹ * (γ⁻¹ * ρ q) ∈ Γ.subgroupOf (D.aux_sym_5807 M) := QuotientGroup.eq.1 (by
      rw [r2, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, r2])
    have := (aux_eq_lem_1600 cn L.1 (aux_sym_4243 i) h (aux_sym_9938 (aux_sym_1524 ((ρ q)⁻¹ * γ)) m)).symm.trans (aux_sym_7718 cn _ (aux_sym_3872.1 ((ρ q)⁻¹ * γ).2) m)
    rw [hV]
    refine (aux_sym_7718 cn _ (aux_sym_3872.1 γ.2) m).trans (congrArg _ ((div_eq_iff (J ((ρ q)⁻¹ * γ) y m k)).2 (this.trans ((mul_comm _ _).trans ?_))))
    congr 2
    simp [mul_assoc]
  let e := (Fintype.equivFin (Fin r → Fin (Fintype.card (D.aux_sym_5807 M ⧸ Γ.subgroupOf (D.aux_sym_5807 M)) + 1))).symm
  have z0 : ∀ y ∈ D.X, aux_sym_78 (V y) ∘ e ≠ 0 := fun y m a => aux_lem_6948 (aux_sym_1489 y m) (funext (e.surjective.forall.2 (congrFun a)))
  have : aux_sym_2733 (aux_sym_6872 g sd.1) k 1 := ⟨le_of_add_le_left sz⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) r 1 := ⟨le_of_add_le_right sz⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) _ 1 := ⟨aux_sym_7635⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) (F B) 1 := ⟨le_rfl⟩
  have : aux_sym_2733 (aux_sym_6872 g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  refine ⟨k * Fintype.card (D.aux_sym_5807 M ⧸ Γ.subgroupOf (D.aux_sym_5807 M)), _, fun y => aux_sym_78 (V y) ∘ e, ⟨v.1, v.2.1, Nat.mul_pos h_step_15031.1 Fintype.card_pos,
    fun a => ⟨?_, fun γ m y x => ?_⟩, z0, fun j f hf => ?_,
    fun x m x' m' ⟨t, t0, p⟩ => ?_⟩, aux_sym_5 (aux_sym_6872 g sd.1) _ 4, aux_sym_5 (aux_sym_6872 g sd.1) _ 4, fun B' b y c => ?_⟩
  · exact aux_sym_9876 ((aux_sym_10006 D).prod_mem (t := Finset.univ) fun q _ => (aux_sym_10006 D).sum_mem (t := Finset.univ) fun i _ => (aux_sym_10006 D).smul_mem
      (((h_step_5116 D).2.2 _ k _ (aux_sym_1524 (ρ q)⁻¹)).1 (aux_iff_lem_1079.1 (aux_sym_4243 i)).1) ((e a i : ℕ) : ℂ)) fun y _ => by simp [aux_sym_78, hV, dotProduct]
  · simp only [Function.comp, aux_sym_78, aux_sym_5670 ⟨γ, m⟩ y x, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    exact congrArg _ (Equiv.prod_comp (MulAction.toPerm (⟨γ, m⟩⁻¹ : D.aux_sym_5807 M)) fun q => (fun i => ((e a i : ℕ) : ℂ)) ⬝ᵥ V y q)
  · obtain ⟨C, hC⟩ := aux_sym_2926 _ _ _ f aux_sym_3872 (aux_iff_lem_1079.2 (mul_assoc k _ j ▸ hf))
    obtain ⟨c, c0, hc⟩ := complex_norm_ne_zero_lem_4 (D.aux_sym_5807 M ⧸ Γ.subgroupOf (D.aux_sym_5807 M)) (Fin r)
    refine ⟨|C| / c ^ j, fun y m => ?_⟩
    obtain ⟨q, -, a⟩ := Finset.exists_min_image Finset.univ (fun q => ‖V y q‖) Finset.univ_nonempty
    have h1 := hC _ (aux_sym_9938 (aux_sym_1524 (ρ q)⁻¹) m)
    rw [show f _ = D.aux_sym_9256 (aux_sym_364 D _) y ^ _ * f y from hf.2 _ ((ρ q)⁻¹).2 y m, ← (eq_inv_smul_iff₀ (J _ y m k)).1 (aux_sym_9435 y q), norm_smul, mul_pow, norm_mul,
      ← norm_pow, ← pow_mul, mul_assoc k, mul_left_comm C] at h1
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, e.surjective.pi_norm_comp]
    refine (le_of_mul_le_mul_left h1 (norm_pos_iff.2 (J _ y m _))).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ ((le_div_iff₀' c0).2 (hc _ (aux_sym_1489 y m)))) j
    exact (Finset.prod_const _).ge.trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) a)
  · obtain ⟨q, c, a⟩ := complex_eq_lem_28 (v := V x) (v' := V x') (e.surjective.forall.2 (congrFun p)) t0 default
    have c0 := left_ne_zero_of_smul (a.symm.trans_ne (aux_sym_1489 x m q))
    rw [aux_sym_9435, aux_sym_9435, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c0 (inv_ne_zero (J _ x' m' k))), smul_smul] at a
    obtain ⟨δ, d1, d2⟩ := g2 _ (aux_sym_9938 (aux_sym_1524 (ρ q)⁻¹) m) _ (aux_sym_9938 (aux_sym_1524 (ρ default)⁻¹) m')
      ⟨_, mul_ne_zero (inv_ne_zero (mul_ne_zero c0 (inv_ne_zero (J _ x' m' k)))) (inv_ne_zero (J _ x m k)), a.symm⟩
    refine ⟨_, mul_mem (ρ default).2 (mul_mem (l d1) ((ρ q)⁻¹).2), ?_⟩
    rw [aux_sym_10665.P.aux_sym_10662, aux_sym_10665.P.aux_sym_10662, ← d2, ← aux_sym_10665.P.aux_sym_10662]
    simp [aux_sym_10665.P.aux_sym_324]
  · have aux_sym_8675 : ∀ j, B ≤ F^[j] B' := fun j => le_trans b (aux_lem_14776 g j.zero_le B')
    have a1 : A 1 (F^[5] B') ≤ F^[6] B' := (aux_le_lem_6523 (by omega) _).trans ((g.le _).trans (Function.iterate_succ_apply' F 5 B').ge)
    choose t t0 t1 using fun q => (va _ (aux_sym_8675 6) _ ((aux_sym_7193 D M _ _ y (le_trans sd.1 (aux_sym_8675 5)) (sd.2.1.1.trans (aux_sym_8675 5)) ((ρ q)⁻¹).2 (fun i j =>
      (aux_lem_1353 (r1 q) ((aux_sym_5 (aux_sym_6872 g sd.1) _ 5).trans (aux_mono_lem_10 g 5 b)) i j).2) (c.mono (aux_lem_14776 g (Nat.zero_le 5) B'))).mono a1)).2
    refine ⟨z0 y c.1.1, ∏ q, t q * D.aux_sym_9256 (aux_sym_364 D ((ρ q)⁻¹ : D.aux_sym_5807 M)) y ^ k, Finset.prod_ne_zero_iff.2 fun q _ =>
      mul_ne_zero (t0 q) (J _ y c.1.1 k), fun a => ?_⟩
    convert aux_lem_7231 (of_complex_card_lem_6 (v := fun q => t q • u (aux_sym_47 ((ρ q)⁻¹ : D.aux_sym_5807 M) y)) (le_trans sd.1 ((aux_sym_8675 6).trans (aux_sym_10656 g _)))
      (aux_sym_7635.trans (g.mono (aux_sym_8675 6))) ((Fintype.card_fin r).le.trans ((le_of_add_le_right sz).trans (g.mono (aux_sym_8675 6)))) (fun p => t1 p.1 p.2.1) (e a))
      ((g.le _).trans ((Function.iterate_add_apply F 2 6 B').ge.trans (aux_lem_14776 g (show 2 + 6 ≤ 9 by omega) B'))) using 1
    simp only [Function.comp, aux_sym_78, aux_sym_9435, ← Finset.prod_mul_distrib, dotProduct_smul, smul_eq_mul]
    exact Finset.prod_congr rfl fun q _ => by rw [mul_assoc, mul_inv_cancel_left₀ (J _ y c.1.1 k)]

end aux_sym_4729.aux_sym_6445.AuxNs6331
