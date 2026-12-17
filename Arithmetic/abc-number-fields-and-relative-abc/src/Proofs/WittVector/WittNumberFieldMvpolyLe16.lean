import Proofs.NumberField.NumberFieldPlaceMvpoly139
import Proofs.NumberField.NumberFieldPlaceMvpolyLe87
import Proofs.WittVector.WittNumberFieldPlaceMem

namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open NumberField Module

private theorem aux_le_lem_9731 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem finrank_log_le_of_number_field_lem_10 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem aux_lem_21760 : numberFieldDef_42 := by
  intro F _ _
  have hd := finrank_log_le_of_number_field_lem_10 F
  have hD : 1 ≤ 1 + numberFieldFinrankLogDef_102 F := by linarith [aux_le_lem_9731 F]
  refine ⟨by simp [numberFieldFinrankLogDef_10, aux_sym_7889], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold numberFieldFinrankLogDef_10
    linarith [one_le_pow₀ (n := B) hd]
  · unfold auxDef_26 numberFieldFinrankLogDef_10
    ring
  · unfold numberFieldFinrankLogDef_10
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end aux_sym_5167.aux_sym_10058.aux_sym_5681

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6557
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.AuxNs2143 aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.V.aux_sym_309.AuxNs3557
open aux_sym_5167.V.aux_sym_309 (AuxNs2862)

namespace AuxNs2830

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_mem_lem_2638 {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (aux_sym_9449 : 0 ≤ t) {Q : AuxStruct4 K dep}
    (hQ : Q ∈ submoduleDef_45 p dep K 1 c) : Q ∈ submoduleDef_45 p dep K ω (t * c) := by
  rw [aux_sym_6919] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) aux_sym_9449)
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have h_step_37899 : 0 ≤ aux_sym_3308 p v := by unfold aux_sym_3308; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) h_step_37899
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem of_mvpoly_lem_300 (m : ℕ) {ι : Type} (x : aux_sym_3628 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (aux_sym_2528 p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (aux_sym_2528 p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, aux_eq_lem_1574, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (aux_lem_23598 _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_eval_eq_of_witt_lem_3 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittRingHomDef_5 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← coeff_eq_of_witt_lem_30, h, eval₂_comp_left, eval_map]
  rfl

theorem coeff_sum_eq_of_mvpoly_lem_37 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_step_16576 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_step_16576 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem witt_eval_mem_lem (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) K (map (wittRingHomDef_5 K m) (mvpolyDef_41 den num e E mon q)) ∈
      aux_sym_8787 p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (aux_sym_3790 p (fun _ : auxDef_117 α β μ => m + 1) K)
        (mvpolyDef_41 den num e E mon i)) := by
  have h := witt_eval_mem_of_mvpoly_lem_2 (p := p) (K := K) m k hk (mvpolyDef_41 den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem witt_lem_24 (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → auxDef_117 α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : auxDef_117 α β μ => n) K)
          (mvpolyDef_41 den num e E mon (.inl l)) := by
  simp only [rel, wittMvpolyRingHomDef, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      witt_eval_of_mvpoly_lem,
    witt_lem_44, mvpolyDef_41, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end AuxNs2830

open AuxNs2830 in
set_option maxHeartbeats 1000000 in
theorem aux_lem_26972 : AuxNs2830 := by
  intro aux_sym_6476 N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden h_step_16576
      hsurj h_step_31128 h_step_54331 aux_sym_4595
    h_step_12634 h_step_29846 h_step_33313 h_step_49831 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, h_step_50015, -⟩ := aux_sym_6476 p (aux_sym_1256.aux_sym_7932 p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have aux_sym_10652 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have h_step_29946 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_step_27585 : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_step_16911 : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have aux_sym_1276 : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have aux_sym_6640 : 1 ≤ k' := by nlinarith
  have h_step_3248 : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have h_step_6618 : a + k ≤ c₀ := by omega
  have h_step_6851 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have aux_sym_9449 : 0 ≤ t := (h_step_31128 (.inl (.inl u))).trans (h_step_54331 (.inl u))
  have h_step_36978 : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast aux_sym_1276
  push_cast at h_step_36978
  have h_step_2641 : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have h_step_42498 : (k : ℝ) ≤ k' := by exact_mod_cast h_step_3248
  have h_step_52941 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast h_step_6618
  have h_step_8411 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast h_step_6851
  have h_step_4308 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_step_41509 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_step_51665 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold AuxNs2862 at h_step_12634
  obtain ⟨𝒳, h_step_867, h_step_2697, hloc, h, aux_sym_8602, hhom, htop⟩ := h_step_12634
  set r : aux_sym_3628 p (β ⊕ Unit ⊕ μ × μ) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_117 α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p))
      (mvpolyDef_41 den num e E mon i) with hr
  set U : ℕ → Unit → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_117 α β μ => m + 1) := fun j _ =>
    aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (auxDef_9153 (β := β) (μ := μ) u j)) ^
      auxDef_303 a G j with hU
  set aux_sym_7106 := aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (m + 1) k' r with aux_sym_3331
  set Z := fun j => null p (aux_sym_1256.aux_sym_7932 p) (m + 1) k' r τ γ U j with aux_sym_5944
  have hx' : ∀ Q ∈ Z 3, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_117 α β μ => m + 1) x Q = 0 := hx
  set aux_sym_768 := fun l : auxDef_117 α β μ => aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p)
      (X l) with h_step_46079
  set aux_sym_4528 := aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p)
    (rename (Sum.inl ∘ Sum.inl) (map (wittRingHomDef_5 (aux_sym_1256.aux_sym_7932 p) m) den)) with h_step_46571
  set aux_sym_5258 := aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : auxDef_117 α β μ)) h) with h_step_53716
  set P := pull p (aux_sym_1256.aux_sym_7932 p) (m + 1) (Sum.inl : α ⊕ β → auxDef_117 α β μ) with hP
  have h_step_17908 := h_step_50015 (Sum.inl : α ⊕ β → auxDef_117 α β μ) Sum.inl_injective
  have hR1 : aux_sym_768 (.inr (.inl 1)) - (1 + aux_sym_768 (.inr (.inl 0)) * aux_sym_4528 ^ E) ∈ aux_sym_7106 := by
    have h1 := witt_eval_mem_lem den num e E mon m k' aux_sym_6640 (.inr (.inl ()))
    simp only [mvpolyDef_41, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have h_step_49090 : ∀ b j, aux_sym_768 (.inr (.inr (.inr (b, j, true)))) - (aux_sym_768 (.inr (.inr (.inl b))) *
      aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : auxDef_117 α β μ))
            (monomial (mon j) (1 : aux_sym_1256.aux_sym_7932 p))) +
      aux_sym_768 (.inr (.inl 2)) * aux_sym_768 (.inr (.inr (.inr (b, j, false))))) ∈ aux_sym_7106 := by
    intro b j
    have h1 := witt_eval_mem_lem den num e E mon m k' aux_sym_6640 (.inr (.inr (b, j)))
    simp only [mvpolyDef_41, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have h_step_14665 : ∀ (ω : auxDef_117 α β μ → ℝ) c A,
      A ∈ submoduleDef_45 p (fun _ : α ⊕ β => m + 1) (aux_sym_1256.aux_sym_7932 p) (ω ∘ Sum.inl) c →
      P A ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) ω c :=
          fun ω c A hA => h_step_17908.1 ω c A hA
  have hP1 : ∀ c A, A ∈ submoduleDef_45 p (fun _ : α ⊕ β => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 c →
      P A ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 c :=
          fun c A hA => h_step_17908.1 1 c A hA
  have h_step_38880 : ∀ f : MvPolynomial (α ⊕ β) (aux_sym_1256.aux_sym_7932 p),
      P (aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) f) = aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (rename Sum.inl f) := h_step_17908.2.2.2.1
  have h_step_8491 : (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (m + 1) k (rel p (aux_sym_1256.aux_sym_7932 p) (m + 1) den num)).map
      P.toLinearMap ≤ aux_sym_7106 :=
    (Submodule.map_mono (aux_le_lem_3350 h_step_3248 _)).trans
        (h_step_17908.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [witt_lem_24 den num e E mon (m + 1) l])
  have h_step_12561 : ∀ (M : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * submoduleDef_45 p (fun _ : α ⊕ β => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 c →
        P A ∈ M.map P.toLinearMap * submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1)
            (aux_sym_1256.aux_sym_7932 p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have h_step_19336 : P (aux_sym_5221 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) den) = aux_sym_4528 := by
    rw [of_witt_mvpoly_lem_10, h_step_38880, rename_rename]
  have h_step_32599 : P (coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) u) = aux_sym_768 (.inl (.inl u)) := by
    rw [aux_lem_9284, h_step_38880, rename_X]
  have h_step_35345 : P (aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (rename (fun s => Sum.inl (e s)) h)) = aux_sym_5258 := by
    rw [h_step_38880, rename_rename]
    rfl
  have hX1 : ∀ l, aux_sym_768 l ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 1 := fun l => by
    simpa using aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) m (1 : auxDef_117 α β μ → ℝ) l
        (by norm_num)
  have h_step_2296 : ∀ l, aux_sym_768 l ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) τ (τ l) :=
    fun l => aux_mem_lem_2213 m τ l (h_step_31128 l)
  have h_step_39227 : (rename (Sum.inl ∘ Sum.inl : α → auxDef_117 α β μ)
      (map (wittRingHomDef_5 (aux_sym_1256.aux_sym_7932 p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((mvpoly_le_of_ring_hom_lem_4 _ den).trans hden)
  have h_step_47211 : aux_sym_4528 ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 N := by
    refine aux_le_lem_9650 ?_ (mvpoly_mem_lem_6 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast h_step_39227
  have h_step_39240 : aux_sym_4528 ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) τ (t * N) := by
    refine aux_le_lem_9650 ?_ (mvpoly_mem_lem_6 m _ τ t aux_sym_9449 fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_step_39227) aux_sym_9449
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact h_step_54331 _
  have h_step_55696 : aux_sym_5258 ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 κ := by
    refine aux_le_lem_9650 ?_ (mvpoly_mem_lem_6 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have h_step_48740 : coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) u ∈ submoduleDef_45 p (fun _ : α ⊕ β => m + 1)
      (aux_sym_1256.aux_sym_7932 p) 1 1 := by
    rw [aux_lem_9284]
    simpa using aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have h_step_23455 : ∀ f, U 0 f = aux_sym_768 (.inr (.inl 1)) := fun _ => pow_one _
  have aux_sym_8118 : ∀ f, U 1 f = aux_sym_768 (.inl (.inl u)) ^ a := fun _ => rfl
  have aux_sym_3777 : ∀ f, U 2 f = aux_sym_768 (.inr (.inl 2)) ^ G := fun _ => rfl
  have h_step_25017 : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, h_step_36155⟩ := hloc Q hQ
    have h_step_40752 : Q - coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) u ^ a * B ∈
        submoduleDef_45 p (fun _ : α ⊕ β => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 (a + k) :=
      sub_mem (aux_le_lem_9650 (by linarith) (h_step_867 hQ))
        (aux_le_lem_9650 (le_of_eq (by ring)) (aux_sym_3570 (aux_mem_lem_1507 h_step_48740 a) hB))
    have h_step_43370 : P (Q - coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) u ^ a * B) =
        P Q - aux_sym_768 (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, h_step_32599]
    have h_step_5591 : aux_sym_4528 ^ E * P (Q - coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) u ^ a * B) ∈
        aux_sym_7106 * submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 k := by
      have h1 := h_step_12561 _ k _ h_step_36155
      rw [map_mul, map_pow, h_step_19336] at h1
      exact mul_le_mul' h_step_8491 le_rfl h1
    have h_step_4428 : P (Q - coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine mem_of_submodule_lem_63 (j := 0) (aux_le_lem_9650 (by linarith) (hP1 _ _ h_step_40752)) ?_ fun f => ?_
      · have h1 := h_step_14665 τ _ _ (aux_mem_lem_2638 (ω := τ ∘ Sum.inl) (fun l => h_step_54331 l) aux_sym_9449 h_step_40752)
        refine aux_le_lem_9650 ?_ h1
        nlinarith
      · rw [h_step_23455 f]
        exact mem_of_submodule_lem_58 le_sup_left le_rfl
            (submodule_mem_lem_14 (N := aux_sym_7106) le_rfl (k := 0)
          (mem_of_submodule_lem_53 le_rfl hR1) (hX1 _) (hP1 _ _ h_step_40752) h_step_5591 (by linarith) (by linarith)
              (by linarith))
    refine mem_of_submodule_lem_63 (j := 1) (aux_le_lem_9650 h_step_42498 (hP1 _ _ (h_step_867 hQ)))
      (aux_le_lem_9650 h_step_33313 (h_step_14665 τ _ _ (h_step_2697 hQ))) fun f => ?_
    rw [aux_sym_8118 f, show P Q = aux_sym_768 (.inl (.inl u)) ^ a * P B + P
        (Q - coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) (m + 1) (β := β) u ^ a * B)
      by rw [h_step_43370]; ring]
    refine add_mem ?_ (mem_of_submodule_lem_53 (by linarith) (Submodule.mem_sup_right h_step_4428))
    exact mem_of_submodule_lem_58 (le_sup_left.trans le_sup_left) (aux_le_lem_9650 h_step_42498)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => h_step_25017 Q hQ
  have h_step_32622 : aux_sym_4528 ^ E * aux_sym_5258 ^ a' ∈ (Z 2 ⊔ aux_sym_7106) * submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1)
      (aux_sym_1256.aux_sym_7932 p) 1 k := by
    have h1 := h_step_12561 _ k _ htop
    rw [map_mul, map_pow, map_pow, h_step_19336, h_step_35345, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV h_step_8491) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have h_step_38924 : aux_sym_5258 = ∑ j, α' j • aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : auxDef_117 α β μ))
          (monomial (mon j) (1 : aux_sym_1256.aux_sym_7932 p))) := by
    have h1 := congrArg (fun F => aux_sym_2528 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : auxDef_117 α β μ)) F))
          (coeff_sum_eq_of_mvpoly_lem_37 mon h_step_16576 hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_step_39682 : ∀ (b : μ) (flag : Bool), ∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, flag)))) ∈
      submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have h_step_38926 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, aux_sym_4528 ^ E * (∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, true)))) - (aux_sym_768 (.inr (.inr (.inl b))) * aux_sym_5258 +
        aux_sym_768 (.inr (.inl 2)) * ∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, false))))) ∈ aux_sym_7106 := by
      rw [h_step_38924, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (h_step_49090 b j)
    have hx2 : aux_sym_768 (.inr (.inr (.inl b))) * aux_sym_5258 ∈ submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1)
        (aux_sym_1256.aux_sym_7932 p) 1 (κ + 2) :=
      aux_le_lem_9650 (by linarith) (aux_sym_3570 (hX1 _) h_step_55696)
    have hz2 : aux_sym_768 (.inr (.inl 2)) * ∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, false)))) ∈
        submoduleDef_45 p (fun _ : auxDef_117 α β μ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 (κ + 2) :=
      aux_le_lem_9650 (by linarith) (aux_sym_3570 (hX1 _) (h_step_39682 b false))
    have hdiff := aux_mem_lem_1730 (M := aux_sym_7106) (by linarith)
        (aux_le_lem_9650 (by linarith) (h_step_39682 b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine mem_of_submodule_lem_63 (j := 2) ?_ ?_ fun f => ?_
    · refine aux_le_lem_9650 ?_ (aux_sym_3570 (aux_mem_lem_1507 h_step_47211 E) (aux_mem_lem_1507 (h_step_39682 b true) (a' + G)))
      push_cast
      nlinarith
    · refine aux_le_lem_9650 ?_ (aux_sym_3570 (aux_mem_lem_1507 h_step_39240 E) (aux_mem_lem_1507 (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (aux_le_lem_9650 (aux_sym_4595 b j) (h_step_2296 _))) (a' + G)))
      push_cast
      nlinarith
    rw [aux_sym_3777 f, show aux_sym_4528 ^ E * (∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (aux_sym_768
          (.inr (.inr (.inl b))) * aux_sym_5258 +
        aux_sym_768 (.inr (.inl 2)) * ∑ j, α' j • aux_sym_768
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * aux_sym_4528 ^ E +
      aux_sym_4528 ^ E * (aux_sym_768 (.inr (.inr (.inl b))) * aux_sym_5258 +
        aux_sym_768 (.inr (.inl 2)) * ∑ j, α' j • aux_sym_768 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (mem_of_submodule_lem_71 (le_sup_right.trans le_sup_left) ?_
        (mem_of_submodule_lem_61 hdiff (aux_mem_lem_1507 h_step_47211 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have aux_sym_7472 : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_117 α β μ => m + 1),
        aux_sym_4528 ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_117 α β μ => m + 1))) =
        (a' + G).choose i • (aux_sym_4528 ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_117 α β μ => m + 1),
          aux_sym_4528 ^ E * ((y * aux_sym_5258) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (aux_sym_4528 ^ E * aux_sym_5258 ^ a') * (y ^ (a' + j) * aux_sym_5258 ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine mem_of_submodule_lem_71 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mem_of_submodule_lem_61 h_step_32622 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 (hX1 _) _) (aux_mem_lem_1507 h_step_55696 j))
            (aux_mem_lem_1507 hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub aux_sym_7472]
        push_cast
        ring
      rw [hc]
      push_cast
      have h_step_24780 : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_117 α β μ => m + 1),
        aux_sym_4528 ^ E * (y ^ i * (aux_sym_768 (.inr (.inl 2)) * z) ^ (G + q)) =
          aux_sym_768 (.inr (.inl 2)) ^ G * (aux_sym_4528 ^ E * y ^ i * z ^ G * (aux_sym_768 (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine mem_of_submodule_lem_58 (le_sup_left.trans le_sup_left) (aux_le_lem_9650 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (aux_sym_3570 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 h_step_47211 E) (aux_mem_lem_1507 hx2 i)) (aux_mem_lem_1507 (h_step_39682 b false) G))
              (aux_mem_lem_1507 hz2 q)))
      have h_step_528 : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have h_step_36918 : ∀ l, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_117 α β μ => m + 1) x (aux_sym_768 l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [h_step_46079, of_mvpoly_lem_300, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have h_step_31994 : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have h_step_5008 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have aux_sym_6395 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [aux_sym_6395]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply aux_sym_8602
    rw [coeff_sum_eq_of_mvpoly_lem_37 mon h_step_16576 hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have aux_sym_10077 : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have h_step_1412 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← aux_sym_3246 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_step_34589 := RingHom.map_det (iterateFrobenius (aux_sym_1256.aux_sym_7932 p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_step_34589]
      exact h_step_1412
    exact h_step_5008 ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := aux_sym_10077
  have aux_sym_398 := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at aux_sym_398
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) aux_sym_398
  · rw [h_step_46571, of_mvpoly_lem_300, eval_rename]
    have h2 := pow_ne_zero (p ^ m) h_step_31994
    rw [coeff_eval_eq_of_witt_lem_3] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, h_step_36918]
    exact hb

end aux_sym_5167.AuxNs105.AuxNs6557

end
