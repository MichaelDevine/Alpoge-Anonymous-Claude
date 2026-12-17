import Proofs.WittVector.WittMvpolySubmoduleEq39

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem aux_eq_lem_294 (hW : mvpolyPrimeCoeffDef_19) {A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)} {t : ℝ}
    (hA : A ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) t) :
    ∃ E₀ ∈ submoduleDef_52 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) (optionDef_14 (auxDef_13499 0 1) 1) t,
        algHomAevalDef_10 p n F E₀ = algHomPrimeDef p n A := by
  have aux_sym_398 : (algHomAevalDef_10 p n F).comp (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) fun _ => wittDef_25 p n) =
      (algHomPrimeDef p n).comp
          (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) fun _ => wittMvpolyPrimeDef_30 p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (coeff_eq_lem_85 p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : aux_sym_384 fun _ : Unit => n, (wittDef_25 p n).coeff u.1.2 ∈
      submoduleDef_85 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) (optionDef_14 (auxDef_13499 0 1) 1)
              ((1 : Unit → ℝ) u.1.1 * aux_sym_3308 p u) := by
    intro u
    have h := coeff_mem_of_option_lem (p := p) (n := n) hW 1 (w := optionDef_14 (auxDef_13499 0 1) 1)
        (by simp [optionDef_14, auxDef_13499])
      (by simp [optionDef_14]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ submoduleDef_85 _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
      ((submoduleDef_52 p (fun _ : Unit => n) (aux_sym_1256.aux_sym_7932 p) 1 t).map
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) fun _ => wittMvpolyPrimeDef_30 p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittDef_25 p n) q,
      aeval_mem_lem_5 (fun u => (wittDef_25 p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun aux_sym_398 q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : algHomDef_97 p n a ∈ submoduleDef_52 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) (optionDef_14
        (auxDef_13499 0 1) 1) 0 :=
      aux_iff_lem_1923.2 fun b _ => aux_le_lem_931 (le_of_option_lem (aux_le_lem_4183 le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := aux_mem_lem_766 h₀ h₁
    rw [zero_add] at h₂
    exact ⟨algHomDef_97 p n a * E₁, h₂, by rw [map_mul, e₁, aux_eq_lem_2776,
        smul_eq_mul, map_mul]⟩

theorem aux_eq_lem_14518 (hW : mvpolyPrimeCoeffDef_19) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)} {E t : ℝ} (h_step_6701 : A ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 E)
    (hA : A ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) t) :
    ∃ E₁, E₁ ∈ submoduleDef_85 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) (optionDef_14 (auxDef_13499 1 d) d) E ∧
      E₁ ∈ submoduleDef_52 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) (optionDef_14 (auxDef_13499 0 1) 1) t ∧
          algHomAevalDef_10 p n F E₁ = algHomPrimeDef p n A := by
  classical
  obtain ⟨E₀, h_step_35869, hψ⟩ := aux_eq_lem_294 hW hA
  have h_step_18435 : ∀ v, auxDef_6558 p n F v ∈ submoduleDef_85 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_13499
      1 d)
      (optionDef_14 (auxDef_13499 1 d) d v.1.1 * aux_sym_3308 p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [coeff_lem_30]
      have h := coeff_mem_lem_18 (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [aux_eq_lem_3394]
      have h := AuxNs2270.aux_mem_lem_684 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := auxDef_13499 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have h_step_12338 : ∀ (a : aux_sym_87 (optionDef_129 n)) (x : aux_sym_1256.aux_sym_7932 p), algHomAevalDef_10 p n F (monomial a x) ∈
      submoduleDef_85 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_13499 1 d)
              (aux_sym_377 p (optionDef_14 (auxDef_13499 1 d) d) a) :=
    fun a x => aeval_mem_lem_12 _ _ h_step_18435 a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => aux_sym_377 p (optionDef_14 (auxDef_13499 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ aux_sym_377 p (optionDef_14 (auxDef_13499 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : algHomAevalDef_10 p n F S₁ + algHomAevalDef_10 p n F S₂ = algHomPrimeDef p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : algHomAevalDef_10 p n F S₁ ∈ submoduleDef_85 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_13499 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : aux_sym_377 p (optionDef_14 (auxDef_13499 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact h_step_12338 a _
  have h2 : ∀ b ∈ (algHomAevalDef_10 p n F S₂).support, aux_sym_377 p (auxDef_13499 1 d) b ≠ E := by
    have hmem : algHomAevalDef_10 p n F S₂ ∈ restrictSupport
        (aux_sym_1256.aux_sym_7932 p) {b | aux_sym_377 p (auxDef_13499 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ aux_sym_377 p (optionDef_14 (auxDef_13499 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show aux_sym_377 p (auxDef_13499 1 d) b ≠ E
      rw [aux_iff_lem_956.1 (h_step_12338 a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have h_step_13798 : algHomPrimeDef p n A ∈ submoduleDef_85 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)
      (auxDef_13499 1 d) E :=
    aux_mem_lem_2688 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Fin 3 => n) (h_step_17055 := auxDef_9200 n)
      (φ := Fin.castSucc) (ω := auxDef_13499 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [auxDef_13499, Fin.ext_iff]) h_step_6701
  have h3 : algHomAevalDef_10 p n F S₂ = algHomPrimeDef p n A - algHomAevalDef_10 p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : algHomAevalDef_10 p n F S₂ = 0 :=
    aux_eq_zero_lem_420 (h3 ▸ Submodule.sub_mem _ h_step_13798 h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : aux_sym_377 p (optionDef_14 (auxDef_13499 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact aux_mem_lem_1791 _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      aux_mem_lem_1521 (aux_mem_lem_1791 _ a _) (aux_iff_lem_1923.1 h_step_35869 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem aux_mem_lem_2229 {k : ℕ} {E : ℝ} (a : aux_sym_87 (optionDef_129 n)) (x : aux_sym_1256.aux_sym_7932 p)
    (h1 : 1 ≤ aux_sym_377 p (optionDef_14 0 1) a) (hk : aux_sym_377 p (optionDef_14 0 1) a ≤ k) (hE : aux_sym_377 p
        (optionDef_14 1 0) a ≤ E) :
    algHomAevalDef_10 p n F (monomial a x) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) * submoduleDef_45 p (fun _ : Fin 3 => n)
          (aux_sym_1256.aux_sym_7932 p) 1 E := by
  have hrel : auxDef_6558 p n F =
      fun v => ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (mvpolyDef_215 p n F) (auxDef_11618 p n v)
          * auxDef_767 p n v := rfl
  rw [algHomAevalDef_10, hrel, aeval_eq_lem_26]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (mvpolyDef_215 p n F) (auxDef_11618 p n v))
        (monomial a (1 : aux_sym_1256.aux_sym_7932 p)) =
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (mvpolyDef_215 p n F)
              (aeval (auxDef_11618 p n) (monomial a (1 : aux_sym_1256.aux_sym_7932 p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, auxDef_11618 p n v ∈ submoduleDef_85 p (fun _ : Unit => n) (aux_sym_1256.aux_sym_7932 p) 1
        (optionDef_14 0 1 v.1.1 * aux_sym_3308 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := AuxNs2270.aux_mem_lem_684 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : AuxStruct4 _ _) ∈ submoduleDef_85 _ _ _ _ (0 * aux_sym_3308 p _)
        rw [zero_mul, ← C_1]
        exact aux_mem_lem_1244 _ 1
    have hq := aeval_mem_lem_12 (auxDef_11618 p n) (optionDef_14 0 1) hφ a (1 : aux_sym_1256.aux_sym_7932 p)
    have hmem : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (mvpolyDef_215 p n F)
        (aeval (auxDef_11618 p n) (monomial a (1 : aux_sym_1256.aux_sym_7932 p))) ∈
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (mvpolyDef_215 p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨aux_mem_lem_1521 hq h1, aux_mem_lem_2085 hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, auxDef_767 p n v ∈ submoduleDef_85 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1
      (optionDef_14 1 0 v.1.1 * aux_sym_3308 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : AuxStruct4 _ _) ∈ submoduleDef_85 _ _ _ _ (0 * aux_sym_3308 p _)
        rw [zero_mul, ← C_1]
        exact aux_mem_lem_1244 _ 1
      · have h := AuxNs2270.aux_mem_lem_684 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact aux_mem_lem_2085 (aeval_mem_lem_12 _ _ hx a x) hE

end lift

theorem aux_lem_25062 (hW : mvpolyPrimeCoeffDef_19) : mvpolyPrimeDef_25 := by
  intro p _ n d k t F A E κ lam s τ hn hF hA h_step_19626 h_step_31185 hκ aux_sym_6910 hs h0 h_step_51736 h1 h_step_48525 h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h_step_3707 : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ aux_sym_6910]
    refine ⟨algHomPrimeDef p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact aux_mem_lem_2085
        (aux_mem_lem_2688 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Fin 3 => n)
        (h_step_17055 := auxDef_9200 n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) h_step_19626
    · have h_step_36194 : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using h_step_51736
        · simpa using h_step_48525
      have hτ : A ∈ submoduleDef_45 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        aux_sym_6919.2 fun b hb => (aux_lem_31732 h_step_36194 b).trans_eq
            (by rw [aux_eq_lem_15864, aux_iff_lem_956.1 hA b hb])
      have hr := AuxNs2270.aux_mem_lem_1915 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Fin 3 => n)
        (h_step_5712 := auxDef_9200 n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine aux_sym_3449 hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, h_step_3707]
      ring
  · have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h_step_3707 : 0 ≤ κ * lam := mul_nonneg hκ aux_sym_6910
    obtain ⟨E₁, h_step_20940, h_step_20698, hψ⟩ := aux_eq_lem_14518 hW hF hA h_step_31185
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => aux_sym_377 p (optionDef_14 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ aux_sym_377 p (optionDef_14 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, auxDef_5342 p n a (some 0) + auxDef_5342 p n a (some
        1) + d * auxDef_5342 p n a (some 2) +
        d * auxDef_5342 p n a none = E ∧ (t : ℝ) ≤ auxDef_5342 p n a (some 2) + auxDef_5342 p n a none := by
      intro a ha
      have e1 := eq_of_prime_lem_16 (p := p) (n := n) (auxDef_13499 1 d) d a
      have e2 := eq_of_prime_lem_16 (p := p) (n := n) (auxDef_13499 0 1) 1 a
      rw [aux_eq_lem_6361, aux_eq_lem_6716, aux_eq_lem_8840, aux_iff_lem_956.1 h_step_20940 a ha] at e1
      rw [aux_eq_lem_6361, aux_eq_lem_6716, aux_eq_lem_8840] at e2
      have ht := aux_iff_lem_1923.1 h_step_20698 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, aux_sym_377 p (optionDef_14 0
        1) a = auxDef_5342 p n a none := fun a => by rw [eq_of_prime_lem_16]; simp
    have hxyz : ∀ a, aux_sym_377 p (optionDef_14 1 0) a = auxDef_5342 p n a (some 0) + auxDef_5342 p n a (some
        1) + auxDef_5342 p n a
        (some 2) :=
      fun a => by rw [eq_of_prime_lem_16]; simp
    have aux_sym_3753 : ∀ a, aux_sym_377 p (optionDef_14 1 d) a =
        auxDef_5342 p n a (some 0) + auxDef_5342 p n a (some 1) + auxDef_5342 p n a (some
            2) + d * auxDef_5342 p n a none :=
      fun a => by rw [eq_of_prime_lem_16]; simp
    have h_step_40865 : ∀ v, auxDef_6558 p n F v ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1
        (optionDef_14 1 d v.1.1 * aux_sym_3308 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [coeff_lem_30]
        have h := coeff_mem_lem_18 (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine aux_mem_lem_1886 (fun l => ?_) (aux_mem_lem_2085 h le_rfl)
        unfold auxDef_13499
        split_ifs
        · simpa using aux_sym_1538
        · simp
      · rw [aux_eq_lem_3394]
        have h := AuxNs2270.aux_mem_lem_684 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact aux_mem_lem_2085 h le_rfl
    have h_step_12159 : ∀ v, auxDef_6558 p n F v ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) τ
        (optionDef_14 τ (d * (1 + s) * lam) v.1.1 * aux_sym_3308 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [coeff_lem_30]
        have h := coeff_mem_lem_18 (p := p) hW hF hj
        have hs' : (mvpolyDef_215 p n F ()).coeff j ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)
            (fun l => (1 + s) * lam * auxDef_13499 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          aux_sym_6919.2 fun b hb => by rw [aux_eq_lem_15864, aux_iff_lem_956.1 h b hb]
        have h_step_19812 : ∀ l, τ l ≤ (1 + s) * lam * auxDef_13499 1 d l := by
          intro l
          unfold auxDef_13499
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using h_step_51736
            · simpa using h_step_48525
            · exact absurd rfl hl
        refine aux_sym_3449 (aux_mem_lem_1886 h_step_19812 hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [aux_eq_lem_3394]
        have h := AuxNs2270.aux_mem_lem_684 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact aux_mem_lem_2085 h le_rfl
    refine ⟨algHomAevalDef_10 p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have h_step_42058 := (hT a (Finset.mem_filter.1 ha).1).1
      refine aux_sym_3449 (aeval_mem_lem _ _ h_step_40865 a _) ?_
      rw [aux_sym_3753]
      nlinarith [le_of_option_lem_7 p n a (some 0), le_of_option_lem_7 p n a (some 1), le_of_option_lem_7 p
          n a (some 2),
        le_of_option_lem_7 p n a none, mul_nonneg (sub_nonneg.2 aux_sym_1538) (le_of_option_lem_7 p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
      obtain ⟨h_step_42058, ht'⟩ := hT a aux_sym_4153
      have aux_sym_9278 : auxDef_5342 p n a none < 1 := by rw [← hg]; exact aux_sym_2090
      have aux_sym_4786 := le_of_option_lem_7 p n a (some 0)
      have aux_sym_9572 := le_of_option_lem_7 p n a (some 1)
      have aux_sym_10464 := le_of_option_lem_7 p n a (some 2)
      have h_step_33771 := le_of_option_lem_7 p n a none
      refine aux_sym_3449 (aeval_mem_lem _ _ h_step_12159 a _) ?_
      rw [eq_of_prime_lem_16, ← h_step_42058]
      nlinarith [mul_le_mul_of_nonneg_right h_step_51736 aux_sym_4786, mul_le_mul_of_nonneg_right h_step_48525 aux_sym_9572,
        mul_le_mul_of_nonneg_right h2' aux_sym_10464,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ auxDef_5342 p n a (some 2) by linarith) h_step_3707]
    · have e : algHomPrimeDef p n A - algHomAevalDef_10 p n F L = algHomAevalDef_10 p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
      obtain ⟨h_step_42058, _⟩ := hT a aux_sym_4153
      have aux_sym_9278 : 1 ≤ auxDef_5342 p n a none := by rw [← hg]; exact not_lt.1 aux_sym_2090
      have aux_sym_4786 := le_of_option_lem_7 p n a (some 0)
      have aux_sym_9572 := le_of_option_lem_7 p n a (some 1)
      have aux_sym_10464 := le_of_option_lem_7 p n a (some 2)
      have h_step_49372 : 0 ≤ (d : ℝ) * auxDef_5342 p n a (some 2) := mul_nonneg (by positivity) aux_sym_10464
      have h_step_10714 : auxDef_5342 p n a none ≤ d * auxDef_5342 p n a none := le_mul_of_one_le_left (by
          linarith) aux_sym_1538
      have h_step_1187 : auxDef_5342 p n a (some 2) ≤ d * auxDef_5342 p n a (some
          2) := le_mul_of_one_le_left aux_sym_10464 aux_sym_1538
      exact aux_mem_lem_2229 a _ (by rw [hg]; exact aux_sym_9278) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end aux_sym_4781.AuxNs6450
