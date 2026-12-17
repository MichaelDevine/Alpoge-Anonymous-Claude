import Proofs.WittVector.WittMvpolyIdeal13
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyIdeal3

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem aux_mem_lem_2085 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : AuxStruct4 K dep} (hP : P ∈ submoduleDef_85 p dep K ω γ) (h : γ ≤ γ') : P ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hP a ha).le.trans h

private theorem aux_mem_lem_262 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : AuxStruct4 K dep} (hP : P ∈ submoduleDef_45 p dep K ω γ) (h : γ ≤ γ') : P ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hP a ha).trans h

private def auxDef_2179 (n : ℕ) (v : aux_sym_384 (auxDef_9200 n)) : aux_sym_384 (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem aux_injective_lem_54 (n : ℕ) : Function.Injective (auxDef_2179 n) := by
  rintro ⟨⟨i, j⟩, aux_sym_6589⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem mem_of_prime_lem_61 {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)}
    (hP : P ∈ submoduleDef_45 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 γ) :
    algHomPrimeDef p n P ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  refine aux_sym_6919.2 fun a ha => ?_
  have hs : (algHomPrimeDef p n P).support = Finset.image
      (Finsupp.mapDomain (auxDef_2179 n)) P.support :=
    support_rename_of_injective (aux_injective_lem_54 n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have aux_sym_8921 : aux_sym_377 p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (auxDef_2179 n) b) = aux_sym_377 p (1 : Fin 2 → ℝ) b := by
    simp only [aux_sym_377, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : aux_sym_384 (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * aux_sym_3308 p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [aux_sym_8921]
  exact aux_sym_6919.1 hP b hb

private theorem aux_lem_25201 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : aux_sym_2528 p dep K (X l) = X (⟨(l, 0), hl⟩ : aux_sym_384 dep) ^ p ^ (dep l - 1) := by
  rw [aux_sym_2528, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (aux_sym_9444.coeff_lem_88 (p := p) (A := K) (⟨(l, 0), hl⟩ : aux_sym_384 dep))

private theorem of_mvpoly_prime_lem_11 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) :
    algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) g) =
      aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (rename Fin.castSucc g) := by
  have aux_sym_1930 : 0 < n := hn
  have h : (algHomPrimeDef p n).comp (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) =
      (aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_lem_25201 i aux_sym_1930, aux_lem_25201
        (Fin.castSucc i) aux_sym_1930]
    exact (map_pow (algHomPrimeDef p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (auxDef_2179 n) _))
  exact DFunLike.congr_fun h g

private theorem finsupp_eq_lem_38 {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : aux_sym_384 dep) (m : ℕ) :
    aux_sym_377 p ω (Finsupp.single v m) = m * (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_sym_377, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : aux_sym_384 dep) (c : ℕ) => c • (ω i.1.1 * aux_sym_3308 p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem mem_of_prime_lem_71 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X l) ∈ submoduleDef_85 p (fun _ : Fin 3 => n)
            (aux_sym_1256.aux_sym_7932 p) ω (ω l) := by
  have aux_sym_1930 : 0 < n := hn
  have hb : aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), aux_sym_1930⟩ : aux_sym_384 (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [aux_lem_25201 l aux_sym_1930]
    exact X_pow_eq_monomial
  refine aux_iff_lem_956.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (finsupp_eq_lem_38 ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem mem_of_mvpoly_prime_lem_9 {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) g ∈ submoduleDef_45 p (auxDef_9200 n)
        (aux_sym_1256.aux_sym_7932 p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => aux_mem_lem_2085
    (mem_of_mvpoly_lem_114 (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem le_of_submodule_lem_48 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem mem_of_submodule_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (AuxStruct4 K fun _ : Fin 3 => n)} {a b : ℝ} {N c : AuxStruct4 K fun _ : Fin 3 => n}
    (hN : N ∈ M * submoduleDef_45 p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ submoduleDef_45 p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * submoduleDef_45 p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * submoduleDef_45 p (fun _ : Fin 3 => n) K 1 a * submoduleDef_45 p (fun _ : Fin 3 => n) K 1 b ≤
      M * submoduleDef_45 p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact le_of_submodule_lem_48 le_rfl (Submodule.mul_le.2 fun x hx y hy => aux_sym_3570 hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem le_of_prime_lem_74 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : aux_sym_3628 p Unit (AuxStruct4 K fun _ : Fin 3 => n)) (h : k ≤ k') : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => aux_mem_lem_262 hx ?_)
  exact_mod_cast h

theorem mvpoly_mem_of_prime_lem (hB : mvpolyDef_229) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)}
        {f : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (aux_sym_706 : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 e)
        (h_step_26455 : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f ∈ aux_sym_7393 p c Q)
    (h0 : ∀ I : aux_sym_87 (auxDef_9200 n), aux_sym_377 p 1 I ≤ c →
      ∃ P ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 j f)) ^ auxDef_7907 K
          (3 * H) j f) 1,
        algHomPrimeDef p n
            (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q) - P ∈
          aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (K + e) (mvpolyDef_215 p n F) * submoduleDef_45 p (fun _ : Fin 3 => n)
              (aux_sym_1256.aux_sym_7932 p) 1 (K + e))
    (h_step_31128 : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 0 * X 1) ^ (2 * H) ∈
      null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 j f)) ^ auxDef_7907 K
          (3 * H) j f) 2 := by
  have h_step_53081 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_step_12015 : ∀ ω : Fin 3 → ℝ, aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 0 * X 1) ^ (2 * H) ∈
      submoduleDef_85 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact aux_mem_lem_1686 (aux_mem_lem_745 (mem_of_prime_lem_71 hn ω 0) (mem_of_prime_lem_71 hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p), a.totalDegree ≤ 4 * H →
      algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) ⊔
          null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 j f)) ^ auxDef_7907
              K (3 * H) j f) 1) *
          submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    intro a ha
    have hfe : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 δ :=
      mem_of_mvpoly_lem_114 (fun _ => hn) hf
    have h_step_26873 := submodule_le_lem_8 hQ hfe h_step_26455
    set c₀ := aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (a * (X 1 ^ (H - δ) * f)) = c₀ * aux_sym_2528 p (auxDef_9200 n)
        (aux_sym_1256.aux_sym_7932 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f = B at h_step_26873 ⊢
    induction h_step_26873 using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (algHomPrimeDef p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (algHomPrimeDef p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (algHomPrimeDef p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have aux_sym_5406 : (X 1 : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : algHomPrimeDef p n (c₀ * (D p (aux_sym_1256.aux_sym_7932 p) I Q * A)) =
          algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q)
              * C := by
        rw [hC, ← map_mul (algHomPrimeDef p n), hc₀, aux_sym_5406]
        refine congrArg (algHomPrimeDef p n) ?_
        simp only [map_mul, map_pow]
        ring
      have h_step_40226 : C ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine mem_of_prime_lem_61
            (aux_mem_lem_262 (aux_sym_3570 (mem_of_mvpoly_prime_lem_9 hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (algHomPrimeDef p n
          (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ K * D p (aux_sym_1256.aux_sym_7932 p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mem_of_submodule_prime_lem_2 hR h_step_40226
        have h2 : aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (K + e) (mvpolyDef_215 p n F) * submoduleDef_45 p
            (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) * submoduleDef_45 p (fun _ : Fin 3 => n)
                (aux_sym_1256.aux_sym_7932 p) 1 k :=
          le_of_submodule_lem_48 (le_of_prime_lem_74 _ (by omega)) fun x hx => aux_mem_lem_262 hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact le_of_submodule_lem_48 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (aux_mem_lem_262 h_step_40226 ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (aux_sym_1256.aux_sym_7932 p) f δ H aux_sym_706 hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (aux_sym_1256.aux_sym_7932 p)
            {aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) ⊔
          null p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) τ (auxDef_3299 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 j f)) ^ auxDef_7907
              K (3 * H) j f) 1) *
          submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    intro w a b ha hb hw
    have hE : aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 0 * X 1) ^ (2 * H) =
        algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (a * (X 1 ^ (H - δ) * f))) +
          aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X (Fin.castSucc w)) ^ (3 * H) *
            algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) b) := by
      have e1 : aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 0 * X 1) ^ (2 * H) =
          algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [of_mvpoly_prime_lem_11 hn]
        simp
      have e2 : algHomPrimeDef p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X w ^ (3 * H))) =
          aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [of_mvpoly_prime_lem_11 hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) b, map_mul
          (algHomPrimeDef p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (le_of_submodule_lem_48 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (mem_of_prime_lem_61 (aux_mem_lem_262 (mem_of_mvpoly_prime_lem_9 hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine aux_mem_lem_2085 (h_step_12015 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine aux_mem_lem_2085 (h_step_12015 τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_step_31128 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 1 0)) ^
          auxDef_7907 K (3 * H) 1 0 = aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)
          (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_280 1 1)) ^
          auxDef_7907 K (3 * H) 1 1 = aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end aux_sym_4781.AuxNs6450
