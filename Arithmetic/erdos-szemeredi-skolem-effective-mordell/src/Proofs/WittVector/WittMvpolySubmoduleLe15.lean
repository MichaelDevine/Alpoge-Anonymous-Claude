module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30
public import Proofs.WittVector.WittMvpolySubmoduleEq33
import Proofs.WittVector.WittMvpolyIdeal3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem le_of_submodule_lem_31 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (AuxStruct4 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem mvpoly_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) :
    algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * B) =
      aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (auxDef_7383 R) ℤ)) ^ K *
        algHomPrimeDef_12 p n R B := by
  have aux_sym_1930 : 0 < n := hn
  have hu : algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1)) =
      aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 1)) := by
    rw [aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, aux_sym_9444.coeff_lem_88 (p := p) (dep := auxDef_9200 n) ⟨((1 : Fin 2), 0), aux_sym_1930⟩,
      aux_sym_9444.coeff_lem_88 (p := p) (dep := fun _ : auxDef_7383 R => n) ⟨((Sum.inl 1 : auxDef_7383 R), 0), aux_sym_1930⟩]
    simp only [map_pow, algHomPrimeDef_12]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]

theorem mvpoly_mem_of_witt_prime_lem (hS : mvpolyPrimeDef_22) (hY : mvpolySubmodulePrimeDef_3) (hE : mvpolySubmodulePrimeDef_2) (aux_sym_10106 : wittPrimeCoeffDef_28) (h5 : wittPrimeDef_8)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)} {τ : auxDef_7383 R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_step_53365 : ∀ j < n, (wittMvpolyPrimeDef_30 p n F).coeff j = (∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 e)
    (h_step_7225 : ∀ i, Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (h_step_52766 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀) (aux_sym_6910 : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (h_step_33150 : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (h_step_31128 : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : aux_sym_87 (auxDef_9200 n)) (hI : (t₀ : ℝ) + aux_sym_377 p 1 I ≤ ν) :
    ∃ P ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) τ
        (auxDef_3299 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R j f)) ^
          auxDef_1303 R (n - 1) K g t₀ j f) 1,
      algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) - P ∈
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (K + e) (mvpolyPrimeAevalDef_18 p n R F) *
          submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 (K + e) := by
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
    rw [eq_of_witt_prime_lem_2 h_step_53365]
    have h_step_25839 := aux_sym_10106 p n d t₀ α β (D p (aux_sym_1256.aux_sym_7932 p) I Q) ((e : ℝ) - aux_sym_377 p 1 I) hn hd hprim hind h_step_41706 h_step_44293
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h_step_25839
  have h_step_15471 : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact mem_of_mvpoly_lem_114 h0 (isHomogeneous_X_pow _ _)
  have h_step_10671 := aux_mem_lem_745 h_step_15471 h_step_41706
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF h_step_10671 (by push_cast; linarith) hA aux_sym_6910 hs hM
    h_step_33150 hτ h_step_31128 hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', h_step_1237⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_step_33096⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have h_step_13890 : P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 (k : ℝ) :=
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hP1 a ha).trans hk'
  have h_step_29637 : (K : ℝ) + ((e : ℝ) - aux_sym_377 p 1 I) ≤ (K : ℝ) + e := by linarith
  have h_step_14665 : P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h_step_33096 a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h_step_29637 (by linarith)) _) aux_sym_6910)
  have h_step_38681 : algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) - P ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k :=
    le_of_submodule_lem_31 (aux_le_lem_3350 _ hk) (fun x hx => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hx a ha).trans hk') hR
  have hB : algHomPrimeDef_12 p n R (D p (aux_sym_1256.aux_sym_7932 p) I Q) ∈
      submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - aux_sym_377 p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact AuxNs2270.aux_mem_lem_1915 (φ := auxDef_2752 R) (fun _ => rfl)
      (aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h_step_41706 a ha).le.trans hle)
  have h_step_22970 : P ∈ (Submodule.span (aux_sym_1256.aux_sym_7932 p)
      {aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (auxDef_7383 R) ℤ)) ^ K} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F)) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← mvpoly_of_prime_lem_3 hn] at h1
    have h2 := sub_mem h1 (le_of_submodule_lem_31 le_sup_right le_rfl h_step_38681)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_step_38128 : P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 ((K : ℝ) + e) ⊓
      submoduleDef_52 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_5544 R) (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, h_step_1237⟩
  have h_step_19626 : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans h_step_52766
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_13890, h_step_14665⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact le_of_submodule_lem_31 le_sup_left le_rfl h_step_22970
  · have hU : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
        (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R 0 (Sum.inl 1))) ^
          auxDef_1303 R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n)) h_step_13890
    rw [one_mul] at h1
    simp only [hU]
    exact le_of_submodule_lem_31 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact le_of_submodule_lem_31 le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (h_step_19626 e') h_step_38128)

end aux_sym_5167.AuxNs191
