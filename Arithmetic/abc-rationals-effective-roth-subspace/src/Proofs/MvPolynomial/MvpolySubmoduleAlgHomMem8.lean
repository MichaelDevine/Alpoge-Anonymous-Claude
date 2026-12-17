import Proofs.WittVector.WittMvpolyMatrix76
import Proofs.General.AuxLtLemmas19

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Helpers

variable {p : ℕ}

private theorem mem_of_submodule_lem_63 [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n}
    {j : ℕ} {x : AuxStruct4 K fun _ : ι => n} (h1 : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_5167.aux_sym_8787 p K n k rr ⊔
      aux_sym_5167.null p K n k rr τ γ U j) * submoduleDef_45 p (fun _ : ι => n) K 1 k) :
    x ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem mem_of_submodule_lem_58 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem mem_of_submodule_prime_lem_4 [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (aux_sym_7932 p) (AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m))}
    {M' : Submodule (aux_sym_7932 p) (AuxStruct4 (aux_sym_7932 p) (auxDef_6823 d r m))}
    (hM : M.map (auxDef_2077 p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)}
    (hx : x ∈ M * submoduleDef_45 p (auxDef_10575 r m) _ 1 a) :
    auxDef_2077 p _ d r m i x ∈ M' * submoduleDef_45 p (auxDef_6823 d r m) _ 1 a := by
  have hN : (submoduleDef_45 p (auxDef_10575 r m) (aux_sym_7932 p) 1 a).map (auxDef_2077 p _ d r m i).toLinearMap ≤
      submoduleDef_45 p (auxDef_6823 d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => aux_sym_2399 p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (auxDef_2077 p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact mem_of_submodule_lem_58 hM hN hx'

private theorem submodule_mem_of_prime_lem_2 [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m))) (a b : ℝ) {x : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)}
    (hx : x ∈ Submodule.span _ S * submoduleDef_45 p (auxDef_10575 r m) _ 1 a ⊔
      submoduleDef_66 p (aux_sym_7932 p) r m k * submoduleDef_45 p (auxDef_10575 r m) _ 1 b) :
    auxDef_2077 p _ d r m i x ∈
      Submodule.span _ ((auxDef_2077 p _ d r m i).toLinearMap '' S) *
          submoduleDef_45 p (auxDef_6823 d r m) _ 1 a ⊔
        submoduleDef_135 p (aux_sym_7932 p) d r m k * submoduleDef_45 p (auxDef_6823 d r m) _ 1 b := by
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (mem_of_submodule_prime_lem_4 i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (mem_of_submodule_prime_lem_4 i (le_of_prime_lem_31 p d r m k i) aux_sym_6589))

private theorem submodule_le_of_prime_lem [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (aux_sym_7932 p) {auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18 ^ G} ⊔
        submoduleDef_66 p (aux_sym_7932 p) r m k).map (auxDef_2077 p _ d r m i).toLinearMap ≤
      Submodule.span (aux_sym_7932 p) {aux_sym_2528 p (auxDef_6823 d r m) _ (X (aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18, i)) ^ G} ⊔
        submoduleDef_135 p (aux_sym_7932 p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (le_of_prime_lem_31 p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, auxDef_6301, of_mvpoly_lem_98, rename_X]

private theorem prod_mem_of_submodule_lem [Fact p.Prime] {d r s l m κ k : ℕ} (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ)
    (hk : d * (auxDef_6229 r s l m + aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → AuxStruct4 (aux_sym_7932 p) (auxDef_6823 d r m))
    (hg : ∀ i, g i ∈ submoduleDef_45 p (auxDef_6823 d r m) _ 1 (auxDef_6229 r s l m) ∧
      g i ∈ submoduleDef_45 p (auxDef_6823 d r m) _ (fun x => τ x.1) (auxDef_5838 r s l m τ) ∧
      g i ∈ (Submodule.span _
          {aux_sym_2528 p (auxDef_6823 d r m) (aux_sym_7932 p) (X (aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18, i)) ^ (aux_sym_5167.aux_sym_349.aux_sym_4230
              m * (l - (2 * s + 1)))} ⊔
        submoduleDef_135 p _ d r m k) *
          submoduleDef_45 p (auxDef_6823 d r m) _ 1 (auxDef_6229 r s l m)) :
    ∏ i, g i ∈ aux_sym_5167.aux_sym_349.submodulePrimeAevalDef p (aux_sym_7932 p) d r m k τ (aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ τ) (aux_sym_5167.aux_sym_349.aux_sym_157 d s l m κ)
        1 := by
  classical
  set G := aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxDef_6229 r s l m := Nat.cast_nonneg _
  have h_step_53081 : (d : ℝ) * (auxDef_6229 r s l m + G) ≤ k := by exact_mod_cast hk
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (aux_sym_7932 p)
      {aux_sym_2528 p (auxDef_6823 d r m) (aux_sym_7932 p) (X (aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18, i)) ^ G} ≤
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 G := fun i => by
    have hX : aux_sym_2528 p (auxDef_6823 d r m) (aux_sym_7932 p) (X (aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18, i)) ∈
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 1 := by
      simpa using mem_of_mvpoly_lem_95 (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (aux_sym_7932 p) (aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using aux_mem_lem_1507 hX G)
  have hy : ∀ i, g i ∈ Submodule.span (aux_sym_7932 p)
      {aux_sym_2528 p (auxDef_6823 d r m) (aux_sym_7932 p) (X (aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18, i)) ^ G} *
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 (auxDef_6229 r s l m) ⊔
      submoduleDef_135 p _ d r m k *
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 (auxDef_6229 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_135 p _ d r m k) _ g
    (β := G + auxDef_6229 r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine mem_of_submodule_lem_63 (rr := aevalDef_15 p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine aux_sym_3449 (prod_mem_lem_31 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg aux_sym_6653 hG]
  · refine aux_sym_3449 (prod_mem_lem_31 _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_5167.aux_sym_349.aux_sym_9676,
      auxDef_5838]
    push_cast; ring
  · obtain ⟨u, hu, v, aux_sym_6589, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_of_submodule_lem_58 ?_ (aux_sym_6652 (by nlinarith [mul_nonneg aux_sym_6653 hG])) hu)
      (mem_of_submodule_lem_58 (le_sup_right.trans le_sup_left) (aux_sym_6652 (by linarith)) aux_sym_6589)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem mem_of_mvpoly_prime_lem_11 (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (h_step_35614 : aux_sym_2528 p _ (aux_sym_7932 p) h ∈ submoduleDef_110 p (aux_sym_7932 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ 0) ∈
      (aux_sym_5167.aux_sym_349.submodulePrimeAevalDef p (aux_sym_7932 p) d r m k τ (aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ τ) (aux_sym_5167.aux_sym_349.aux_sym_157 d s l m κ) 1 ⊔
          submoduleDef_135 p (aux_sym_7932 p) d r m k) *
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 ((aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨aux_sym_4352, -, h_step_54914⟩ := aux_le_lem_7309 s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := aux_sym_2528 p (auxDef_10575 r m) _
    (aeval (![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a] : Fin 2 → MvPolynomial
        (aux_sym_5167.aux_sym_349.AuxStruct24 r) (aux_sym_7932 p)) h)
  have aux_sym_3753 := mvpoly_submodule_mem_of_prime_lem p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    h_step_35614
  have h_step_36822 : aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ 0) =
      ∏ i, auxDef_2077 p _ d r m i y := by
    simp [mvpolyProdDef_7, y, of_mvpoly_lem_98, mvpoly_aeval_lem_8]
  rw [h_step_36822]
  have hg0 : (0 : ℝ) ≤ auxDef_9942 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxDef_6229 r s l m := Nat.cast_nonneg _
  have h_step_11070 : (0 : ℝ) ≤ r * δ := by positivity
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (aux_sym_7932 p) ((auxDef_2077 p _ d r m i).toLinearMap '' submoduleDef_68 p r s l m k τ) ≤
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 (auxDef_6229 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact aux_sym_2399 p d r m i 1 _ Q hQ.2.1)
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_135 p _ d r m k)
    (fun i => Submodule.span _ ((auxDef_2077 p _ d r m i).toLinearMap '' submoduleDef_68 p r s l m k τ))
    (fun i => auxDef_2077 p _ d r m i y)
    (β := auxDef_6229 r s l m + (2 * auxDef_9942 r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => submodule_mem_of_prime_lem_2 d r m k i _ _ _ aux_sym_3753)
    (fun i => aux_sym_2399 p d r m i 1 _ _ (mvpoly_aeval_mem_of_prime_lem p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (aux_le_lem_10176 d r s l m κ δ hd hr hδ)
  push_cast at hb
  have aux_sym_6767 : ∏ i, Submodule.span (aux_sym_7932 p)
      ((auxDef_2077 p _ d r m i).toLinearMap '' submoduleDef_68 p r s l m k τ) ≤
        aux_sym_5167.aux_sym_349.submodulePrimeAevalDef p (aux_sym_7932 p) d r m k τ (aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ τ) (aux_sym_5167.aux_sym_349.aux_sym_157 d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine prod_mem_of_submodule_lem τ ((aux_le_lem_4230 d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_step_47964⟩ := hg (Finset.mem_univ i)
    rw [← h_step_47964]
    exact ⟨aux_sym_2399 p d r m i 1 _ Q hQ.2.1, aux_sym_2399 p d r m i τ _ Q hQ.2.2,
      mem_of_submodule_prime_lem_4 i (submodule_le_of_prime_lem d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, aux_sym_6589, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_of_submodule_lem_58 (aux_sym_6767.trans le_sup_left) (aux_sym_6652 ?_) hu)
    (mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 ?_) aux_sym_6589)
  · nlinarith [mul_nonneg aux_sym_6653 hK0]
  · nlinarith

end aux_sym_4781.AuxNs2318
