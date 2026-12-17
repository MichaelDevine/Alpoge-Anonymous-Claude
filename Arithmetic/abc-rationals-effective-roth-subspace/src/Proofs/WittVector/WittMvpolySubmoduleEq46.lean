import Proofs.WittVector.WittMvpolyIdeal13
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyAlgHom5

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem eq_of_witt_prime_lem_4 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (AuxStruct4 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    wittIdealPrimeDef p K dep n f t = wittIdealPrimeDef p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [wittIdealPrimeDef, wittIdealPrimeDef, he]

private theorem aux_sym_3449 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep}
        (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem le_of_prime_lem_74 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (h : k ≤ k') : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => aux_sym_3449 hk hx)

private theorem le_of_submodule_lem_31 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (AuxStruct4 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem of_prime_lem_8 {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K) =
      aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K := by
  have hu : algHomPrimeDef p n ((aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1).coeff 0) =
      (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (AuxNs2270.witt_alg_hom_lem (p := p) (K := aux_sym_1256.aux_sym_7932 p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (h_step_5712 := auxDef_9200 n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow, hu]

theorem mvpoly_mem_of_witt_prime_lem_2 (hS : mvpolyPrimeDef_25) (aux_sym_10106 : wittPrimeCoeffDef_11)
    (h5 : wittPrimeDef_2) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_step_53365 : ∀ j < n, (wittMvpolyPrimeDef_30 p n F).coeff j = (∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 e)
    (h_step_7225 : ∀ i, Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (aux_sym_6910 : 0 ≤ lam)
        (hs : 0 ≤ s)
    (h_step_31128 : 0 ≤ τ 0) (h_step_30010 : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (h_step_39663 : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (h_step_21318 : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : aux_sym_87 (auxDef_9200 n)) (hI : (t₀ : ℝ) + aux_sym_377 p 1 I ≤ ν) :
    ∃ P ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) τ
        (auxDef_3299 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 j f)) ^ auxDef_7907 K
            g j f) 1,
      algHomPrimeDef p n
          (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) - P ∈
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (K + e) (mvpolyDef_215 p n F) * submoduleDef_45 p (fun _ : Fin 3 => n)
            (aux_sym_1256.aux_sym_7932 p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ auxDef_9200 n l := fun _ => hn
  have h_step_47511 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_step_44293 : ∀ i, D p (aux_sym_1256.aux_sym_7932 p) I Q ∈
      wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (h_step_7225 i) (by linarith)
    rwa [sub_sub_cancel] at this
  have h_step_41706 : D p (aux_sym_1256.aux_sym_7932 p) I Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 ((e : ℝ) - aux_sym_377 p 1 I) :=
    aux_mem_lem_504 I hQ
  have hA : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q ∈
      wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) (t₀ : ℝ) := by
    rw [eq_of_witt_prime_lem_4 h_step_53365]
    have h_step_25839 := aux_sym_10106 p n d t₀ α β (D p (aux_sym_1256.aux_sym_7932 p) I Q)
        ((e : ℝ) - aux_sym_377 p 1 I) hn hd hprim hind h_step_41706 h_step_44293
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h_step_25839
  have h_step_15471 : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact mem_of_mvpoly_lem_114 h0 (isHomogeneous_X_pow _ _)
  have h_step_10671 := aux_mem_lem_745 h_step_15471 h_step_41706
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF h_step_10671
      (by push_cast; linarith) hA hκ aux_sym_6910 hs
    h_step_31128 h_step_30010 hτ1 h_step_39663 hτ2 h_step_21318
  rw [Nat.cast_add] at hP
  have h_step_29637 : (K : ℝ) + ((e : ℝ) - aux_sym_377 p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, le_of_submodule_lem_31 le_rfl (fun x hx => aux_sym_3449 h_step_29637 hx) hR⟩
  have h_step_13890 : P ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 (k : ℝ) :=
    aux_sym_3449 hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - aux_sym_377 p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_14665 : P ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    aux_sym_3449 (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6910) (Submodule.mem_inf.1 hP).2
  have aux_sym_5308 : algHomPrimeDef p n (D p (aux_sym_1256.aux_sym_7932 p) I Q) ∈ submoduleDef_45 p (fun _ : Fin 3 => n)
      (aux_sym_1256.aux_sym_7932 p) 1 (k : ℝ) :=
    AuxNs2270.aux_mem_lem_1915 (φ := Fin.castSucc) (fun _ => rfl)
      (aux_sym_3449 (by linarith) (aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h_step_41706 a ha).le))
  have hcases : ∀ (M : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n))
      (u : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n),
      (u = aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (aux_sym_1256.aux_sym_7932 p) {u} ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k
          (mvpolyDef_215 p n F) ⊔ M) *
        submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : algHomPrimeDef p n
        (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) ∈
          (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K} ⊔
            aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) ⊔ M) * submoduleDef_45 p (fun _ : Fin 3 => n)
                (aux_sym_1256.aux_sym_7932 p) 1 (k : ℝ) := by
        rw [map_mul, of_prime_lem_8]
        exact le_of_submodule_lem_31 (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) aux_sym_5308)
      have h2 : algHomPrimeDef p n
          (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) - P ∈
          (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K} ⊔
            aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) ⊔ M) * submoduleDef_45 p (fun _ : Fin 3 => n)
                (aux_sym_1256.aux_sym_7932 p) 1 (k : ℝ) :=
        le_of_submodule_lem_31
            ((le_of_prime_lem_74 (mvpolyDef_215 p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => aux_sym_3449 (h_step_29637.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n)) h_step_13890
      rw [one_mul] at this
      exact le_of_submodule_lem_31 (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_13890, h_step_14665⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [mvpolyDef_280, auxDef_7907]

end aux_sym_4781.AuxNs6450
