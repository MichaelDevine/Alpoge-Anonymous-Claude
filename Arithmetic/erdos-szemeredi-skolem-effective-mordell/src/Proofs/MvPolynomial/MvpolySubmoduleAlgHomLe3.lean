module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30
public import Proofs.WittVector.WittMvpolySubmoduleEq33
public import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyIdeal3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem le_of_submodule_lem_31 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (AuxStruct4 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem mvpoly_mem_of_prime_lem_4 (hB : mvpolyDef_325) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)}
    {f : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)} {τ : auxDef_7383 R → ℝ} (hn : 1 ≤ n) (aux_sym_706 : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 e)
    (h_step_26455 : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f ∈ aux_sym_7393 p c Q)
    (h0 : ∀ I : aux_sym_87 (auxDef_9200 n), aux_sym_377 p 1 I ≤ c →
      ∃ P ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R j f)) ^
            auxDef_1303 R (n - 1) K (3 * H) t₀ j f) 1,
        algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) - P ∈
          aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (K + e) (mvpolyPrimeAevalDef_18 p n R F) *
            submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 (K + e))
    (h_step_31128 : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R j f)) ^
          auxDef_1303 R (n - 1) K (3 * H) t₀ j f) 2 := by
  have h_step_53081 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have aux_sym_1930 : 0 < n := hn
  have h_step_24205 : ∀ l : auxDef_7383 R, aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X l) =
      X (⟨(l, 0), aux_sym_1930⟩ : aux_sym_384 fun _ : auxDef_7383 R => n) ^ p ^ (n - 1) := fun l => by
    rw [aux_sym_2528, aeval_X, aux_sym_9444.coeff_lem_88 (p := p) (dep := fun _ : auxDef_7383 R => n) ⟨(l, 0), aux_sym_1930⟩]
    rfl
  have h_step_12015 : ∀ ω : auxDef_7383 R → ℝ,
      aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        submoduleDef_85 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact aux_mem_lem_1686 (aux_mem_lem_745 (mem_of_prime_lem_46 ω (l := Sum.inl 0) hn) (mem_of_prime_lem_46 ω (l := Sum.inl 1) hn)) _
  have h_step_13798 : ∀ g : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p), algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) g) =
      aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (rename (auxDef_2752 R) g) := fun g => by
    have h : (algHomPrimeDef_12 p n R).comp (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) =
        (aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)).comp (rename (auxDef_2752 R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, h_step_24205,
        aux_sym_2528, aeval_X, aux_sym_9444.coeff_lem_88 (p := p) (dep := auxDef_9200 n) ⟨(i, 0), aux_sym_1930⟩, map_pow, algHomPrimeDef_12]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have h_step_30270 : ∀ {γ : ℝ} {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)}, P ∈ submoduleDef_45 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 γ →
      algHomPrimeDef_12 p n R P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 γ := fun hP =>
    AuxNs2270.aux_mem_lem_1915 (φ := auxDef_2752 R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n}, γ ≤ γ' →
      P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 γ →
      P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 γ' := fun h hP =>
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p), a.totalDegree ≤ 4 * H →
      algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) ⊔
          null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R j f)) ^
              auxDef_1303 R (n - 1) K (3 * H) t₀ j f) 1) *
          submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    intro a ha
    have hfe : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 δ :=
      mem_of_mvpoly_lem_114 (fun _ => hn) hf
    have h_step_26873 := submodule_le_lem_8 hQ hfe h_step_26455
    set c₀ := aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f = B at h_step_26873 ⊢
    induction h_step_26873 using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have aux_sym_5406 : (X 1 : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : algHomPrimeDef_12 p n R (c₀ * (D p (aux_sym_1256.aux_sym_7932 p) I Q * A)) =
          algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) * C := by
        rw [hC, ← map_mul (algHomPrimeDef_12 p n R), hc₀, aux_sym_5406]
        congr 1
        simp only [map_mul, map_pow]
        ring
      have h_step_40226 : C ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine h_step_30270 (aux_sym_6919.2 fun b hb => (aux_sym_6919.1 (aux_sym_3570 (aux_mem_lem_212 (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K *
        D p (aux_sym_1256.aux_sym_7932 p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mem_of_submodule_lem_61 hR h_step_40226
        have h2 : aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (K + e) (mvpolyPrimeAevalDef_18 p n R F) *
            submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) *
              submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k :=
          le_of_submodule_lem_31 (aux_le_lem_3350 _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact le_of_submodule_lem_31 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ h_step_40226)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (aux_sym_1256.aux_sym_7932 p) f δ H aux_sym_706 hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (aux_sym_1256.aux_sym_7932 p)
            {aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (auxDef_2752 R w)) ^ (3 * H)} ⊔
          aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) ⊔
          null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R j f)) ^
              auxDef_1303 R (n - 1) K (3 * H) t₀ j f) 1) *
          submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    intro w a b ha hb hw
    have hE : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (a * (X 1 ^ (H - δ) * f))) +
          aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (auxDef_2752 R w)) ^ (3 * H) *
            algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) b) := by
      have e1 : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [h_step_13798]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : algHomPrimeDef_12 p n R (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X w ^ (3 * H))) =
          aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (auxDef_2752 R w)) ^ (3 * H) := by
        rw [h_step_13798]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) b, map_mul (algHomPrimeDef_12 p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (le_of_submodule_lem_31 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (h_step_30270 (aux_mem_lem_212 (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have h_step_6856 : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k :=
    aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 (h_step_12015 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_6856, ?_⟩, ?_⟩)
  · refine aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 (h_step_12015 τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_step_31128 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R 1 (Sum.inl 0))) ^
            auxDef_1303 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (auxDef_2752 R 0)) ^ (3 * H) := by
        show aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R 1 (Sum.inl 1))) ^
            auxDef_1303 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (auxDef_2752 R 1)) ^ (3 * H) := by
        show aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 R 1 (Sum.inr e'))) ^
            auxDef_1303 R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n)) h_step_6856
      rw [one_mul] at h1
      simp only [hU]
      exact le_of_submodule_lem_31 (le_sup_left.trans le_sup_left) le_rfl h1

end aux_sym_5167.AuxNs191
