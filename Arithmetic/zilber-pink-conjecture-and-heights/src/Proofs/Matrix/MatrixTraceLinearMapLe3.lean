import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.MvPolynomial.MvpolyMatrixDet237
import Proofs.General.AuxLeLemmas198
import Proofs.Matrix.MatrixTraceComplex5
import Proofs.Polynomial.PolyMatrixDetLe6

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Complex Finset Lie
open W (aux_sym_816 aux_sym_1372 auxDef_194)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985 MatrixStruct4 aux_sym_6058 AuxNs3581)
open LT.A (aux_sym_5908 aux_lem_13469 aux_eq_lem_13864)
variable {Φ Ψ : ℕ → ℕ} {aux_sym_6930 : ℕ}
theorem aux_sym_3818 (g : aux_sym_4729.AuxStruct114 Φ) (R j k : ℕ) (h : j < k := by omega) : Φ (Φ^[j] R) ≤ Φ^[k] R :=
  (Function.iterate_succ_apply' Φ j R).ge.trans (aux_sym_4729.aux_sym_5021.up g R _ _ h)
theorem aux_le_lem_7784 {x n : ℤ} {a b : ℕ} (v : |x| ≤ a) (w : a + 1 ≤ b) (h : x = n ∨ x = n + 1) : |n| ≤ b := by
  rw [abs_le] at v ⊢
  omega
theorem aux_ne_zero_lem_550 {D : AuxStruct54} (a : auxDef_194 D) {J} (x : J ∈ D.X) : J ≠ 0 := fun z => a.1 (by
  obtain ⟨Y, -, -, e⟩ := (L.aux_lem_25823 _ _ J (connectedComponentIn_subset _ _ x)).2.2.2.2.2.1 _
    ((connectedComponentIn_eq x).le (mem_connectedComponentIn D.mem))
  rw [e, z, mulVec_zero])
theorem of_matrix_linear_map_lem_4 (g : aux_sym_4729.AuxStruct114 Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {D : AuxStruct54} {E J m} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {K K' : aux_sym_9930 ι}
    {β : Matrix ι (Fin m) ℂ} (h : aux_sym_4729.aux_sym_5021.aux_sym_5292 aux_sym_6930 E D J ρ) (b : aux_sym_4729.aux_sym_5021.aux_sym_10453 aux_sym_6930 β) (k : aux_sym_4729.aux_sym_5021.aux_sym_10453 aux_sym_6930 K) (k' : aux_sym_4729.aux_sym_5021.aux_sym_10453 aux_sym_6930 K') (i) :
    aux_sym_4729.aux_sym_5021.aux_sym_5292 (Φ^[2] aux_sym_6930) E D J (![ρ, aux_sym_4629 ρ K K'] i) ∧ aux_sym_4729.aux_sym_5021.aux_sym_10453 (Φ^[2] aux_sym_6930) (![β, K' * β] i) := by
  have l := aux_sym_4729.aux_sym_5021.aux_sym_4613 g
  have u := h.mono (aux_sym_4729.aux_sym_5021.up g aux_sym_6930 0 2)
  exact Fin.forall_fin_two (p := fun i => aux_sym_4729.aux_sym_5021.aux_sym_5292 (Φ^[2] aux_sym_6930) E D J (![ρ, aux_sym_4629 ρ K K'] i) ∧ aux_sym_4729.aux_sym_5021.aux_sym_10453 (Φ^[2] aux_sym_6930) (![β, K' * β] i)).2
    ⟨⟨u, b.mono (aux_sym_4729.aux_sym_5021.up g aux_sym_6930 0 2)⟩, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun x => aux_sym_4729.aux_sym_5021.aux_lem_2140 g (aux_sym_4729.aux_sym_5021.aux_sym_8675 g h.1.1) (h.2.2.2.1.trans (l _)) (k'.mono (l _))
      (aux_sym_4729.aux_sym_5021.aux_lem_2140 g h.1.1 h.2.2.2.1 (h.2.2.2.2 x) k)⟩, (aux_sym_4729.aux_sym_5021.aux_lem_2140 g h.1.1 h.2.2.2.1 k' b).mono (l _)⟩ i
theorem aux_lem_15454 (g : aux_sym_4729.AuxStruct114 Φ) {D : AuxStruct54} (a : auxDef_194 D) {J m} (x : J ∈ D.X) {ϱ : Fin D.n → aux_sym_5046 m ℚ} {q : ℚ} (s : aux_sym_4729.aux_sym_2788 D aux_sym_6930) (j : aux_sym_4729.aux_sym_5021.aux_sym_8288 aux_sym_6930 J)
    (l : m ≤ aux_sym_6930) (r : ∀ k, aux_sym_4729.AuxNs4330 aux_sym_6930 (ϱ k)) (h : ((∑ k, J k • aux_sym_1372 (ϱ k)) ^ 2).trace = q * (J ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ J)) {N N' : ℕ} (u : N ≤ aux_sym_6930)
    (v : N' ≤ aux_sym_6930) : aux_sym_4729.aux_sym_1701 (Φ^[8] aux_sym_6930) (q * N / N') := by
  have b := aux_sym_4729.aux_sym_5021.aux_sym_3013 g s.1
  have w := fun j => aux_sym_4729.aux_sym_5021.up g aux_sym_6930 0 j
  have n := fun j => (Fintype.card_fin _).trans_le (s.2.1.1.trans (w j))
  have c := fun j => (Fintype.card_fin _).trans_le (l.trans (w j))
  have z := (aux_sym_122.aux_lem_24295 x).dotProduct_mulVec_pos (aux_ne_zero_lem_550 a x)
  rw [star_trivial, aux_sym_122.aux_lem_31129, L.aux_eq_lem_13542, neg_pos] at z
  have X : aux_sym_4729.aux_sym_5021.aux_sym_10453 (Φ aux_sym_6930) (∑ k, J k • aux_sym_1372 (ϱ k)) := fun p q => by
    rw [Matrix.sum_apply]; exact aux_sym_4729.aux_sym_5021.sum_mem_of_finset_lem_21 g s.1 (n 0) j fun k => aux_sym_4729.aux_sym_5021.aux_sym_2284 (Rat.castHom ℝ) (r k p q)
  have t := aux_sym_4729.aux_sym_5021.aux_lem_2683 g (b 5) (aux_sym_4729.AuxNs924.aux_sym_8505 (aux_sym_4729.aux_sym_5021.sum_mem_of_finset_lem_30 g (b 2) (s := univ) (c 2) fun p _ => aux_sym_4729.aux_sym_5021.aux_lem_2140 g (b 1) (c 1) X X p p) (aux_sym_3818 g aux_sym_6930 2 5))
    (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_4729.aux_sym_5021.sum_mem_of_finset_lem_21 g (b 4) (s := univ) (n 4) (j.mono (w 4)) (aux_sym_4729.aux_sym_5021.of_matrix_card_lem_8 g (b 3) (n 3) (aux_sym_4729.aux_sym_5021.aux_lem_4616 g ⟨s.1, s.2.1⟩) (j.mono (w 3)))))
  have i : ∀ {N : ℕ} k, N ≤ aux_sym_6930 → aux_sym_4729.aux_sym_1701 (Φ^[k] aux_sym_6930) (N : ℚ) := fun k u => Int.cast_natCast (R := ℚ) _ ▸
    aux_sym_4729.AuxNs924.aux_lem_17504 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 (u.trans (w k)))) (aux_sym_4729.aux_sym_5021.aux_sym_6691 (b k))
  rw [div_eq_mul_inv]
  refine aux_sym_4729.aux_sym_5021.aux_lem_2683 (F := Φ) g (b 7) (aux_sym_4729.aux_sym_5021.aux_lem_2683 (F := Φ) g (b 6) (aux_sym_4729.aux_sym_5021.aux_sym_7484 (Rat.castHom ℝ) Rat.cast_injective ?_) (i 6 u)) (aux_sym_4729.AuxNs924.aux_lem_4805 (i 7 v))
  rw [show Rat.castHom ℝ q = _ from (eq_mul_inv_iff_mul_eq₀ z.ne).2 h.symm, sq]
  exact t
theorem matrix_le_lem_8 (g : aux_sym_4729.AuxStruct114 Φ) (pj : aux_sym_4729.aux_sym_5021.aux_sym_8800 Φ) (mv : aux_sym_4729.aux_sym_5021.auxDef_899 Φ) (tb : matrixDef_110) {D : AuxStruct54} (a : auxDef_194 D) (b : aux_sym_4729.aux_sym_5021.AuxNs3581 aux_sym_6930 D) : ∃ J ∈ D.X,
    ∃ (E : aux_sym_6424) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : AuxNs2409 D.L J E A ⊤), aux_sym_3590 E ∧ P.aux_sym_142 ∧ aux_sym_4729.aux_sym_5021.aux_sym_5458 (Φ^[2] aux_sym_6930) P ∧ r ≤ aux_sym_6930 ∧
      aux_sym_2427 A (Set.range P.μ) := by
  classical
  obtain ⟨sd, J, x, E, r, A, P, cm, F, aux_sym_4960, r2, sp⟩ := b
  obtain ⟨aux_sym_1009, -, -, sj⟩ := pj D aux_sym_6930 J E r A ⊤ P ⟨sd.1, sd.2.1⟩ x cm sp
  replace sp := sp.mono (aux_sym_4729.aux_sym_5021.aux_sym_4613 g aux_sym_6930)
  have x' := connectedComponentIn_subset _ _ x
  have aux_sym_4502 : D.X = aux_sym_94 D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := aux_sym_8482 cm
  have aux_sym_6568 : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.aux_sym_4629, ((hp σ _).2 fun _ _ => rfl).2 h, aux_eq_lem_13864 P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.aux_ne_zero_lem_798 P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.aux_lem_25823 _ _ J x').2.2.2.2.2.1 _ (aux_sym_4502.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.aux_sym_1814.1 aux_sym_4960 r2 (Set.forall_mem_image.2 fun σ _ => aux_lem_18498 P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, aux_sym_6568 σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m, h_step_34343, -⟩ := mv ⟨_, _, J, x'⟩ E r _ (aux_sym_10513 P e) (Φ aux_sym_6930) (aux_sym_4729.aux_sym_5021.aux_iff_lem_965.2 ⟨.mono (aux_sym_4729.aux_sym_5021.aux_sym_4613 g aux_sym_6930) ⟨sd.1, sd.2.1⟩,
    sj L.aux_lem_29828⟩) cm ⟨sp.1, fun i => sp.2 _⟩ (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (aux_sym_5425 _ · _) (neg_neg _)).mp (Top.U.aux_lem_16493 (h _ (aux_sym_6568 σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, aux_eq_lem_13864 P k]
  refine ⟨J', aux_sym_4502.ge y, E, r, _, P', cm, F', h_step_34343, aux_sym_1009.trans sd.2.1.1, m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, aux_sym_6568 σ k, (neg_neg _).symm⟩]
theorem aux_lem_21083 (ge : aux_sym_4729.aux_sym_5021.aux_sym_10637 Φ Ψ) (tb : matrixDef_110) (lv : aux_sym_3085) (cut : AuxNs4361) (aux_sym_9246 : auxDef_4768) (aux_sym_893 : traceSumDef) (gen : aux_sym_8992) (h_step_12234 : aux_sym_4729.aux_sym_5021.aux_sym_8800 Φ) (mv : aux_sym_4729.aux_sym_5021.auxDef_899 Φ)
    (aux_sym_2405 : aux_sym_4729.aux_sym_5021.auxDef_11346 Φ) (aux_sym_7321 : aux_sym_4729.aux_sym_5021.auxDef_8355 Φ) (psi : aux_sym_4729.aux_sym_5021.auxDef_8735 Φ) (aux_sym_1950 : aux_sym_4729.aux_sym_5021.complexFinsetProdDef Φ) (h_step_9731 : aux_sym_4729.aux_sym_5021.aux_sym_3376 Φ) (sub : aux_sym_4729.aux_sym_5021.aux_sym_7659 Φ) (aux_sym_3790 : aux_sym_4729.aux_sym_5021.auxDef_6783 Φ) : aux_sym_4729.aux_sym_5021.auxDef_5371 Ψ := by
  intro D aux_sym_6930 h_step_31792 aux_sym_879 pS
  classical
  have aux_sym_8744 := ge.1
  have aux_sym_2382 := pS.aux_sym_6542
  have aux_sym_6869 := aux_sym_4729.aux_sym_5021.aux_sym_3013 aux_sym_8744 pS.1.1
  have ex := fun j (l : j < 99) => (aux_sym_3818 aux_sym_8744 aux_sym_6930 j 99 l).trans (ge.aux_sym_333 aux_sym_6930 99)
  obtain ⟨J, aux_sym_5952, E, r, A, P, cm, F, sp, rR, ϖ, s, col, I', β₀, π, t⟩ := matrix_le_lem_8 aux_sym_8744 h_step_12234 mv tb h_step_31792 pS
  replace rR := fun j => rR.trans (aux_sym_4729.aux_sym_5021.up aux_sym_8744 aux_sym_6930 0 j)
  obtain ⟨sc, aux_sym_2220, -⟩ := aux_sym_2405 r A ϖ s col E 1 0 t.ws (fun i => ⟨one_mem _, by simp⟩) (fun _ _ _ => by simp) _ (aux_sym_6869 2) (rR 2)
  replace sc := fun j (l : 2 < j) => sc.trans (aux_sym_3818 aux_sym_8744 aux_sym_6930 2 j l)
  obtain ⟨o, N₀, aux_sym_3759, ho⟩ := t.pr
  obtain ⟨p, hp⟩ := aux_sym_8482 cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, aux_sym_6544⟩ : ∃ n : aux_sym_5908 → ℤ, (∀ σ τ : aux_sym_5908, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ aux_sym_10408 s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, aux_lem_13469 P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, aux_eq_lem_13864 P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.aux_sym_4629, aux_eq_lem_13864 P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  have nb : ∀ σ, |n σ| ≤ (Φ^[4] aux_sym_6930 : ℕ) := fun σ => by
    obtain ⟨q, u⟩ := card_pos.1 (aux_sym_3759.trans_eq (ho 0).2.symm)
    have := aux_sym_6544 0 σ ⟨q, (mem_filter.1 u).1⟩ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 u).2.1⟩)
    have k := Top.U.box P (connectedComponentIn_subset _ _ aux_sym_5952) σ
    have v : |q ⬝ᵥ P.μ σ| ≤ _ := aux_sym_2902.aux_sym_5562.aux_sym_2926 (b := 1) (aux_sym_2220 q (mem_filter.1 u).1) fun i => abs_le.2 ⟨k.1 i, k.2 i⟩
    have w := (aux_sym_4729.AuxNs4961.ad (aux_sym_6869 3) (aux_sym_4729.AuxNs4961.aux_sym_255 (aux_sym_6869 3) (j := 0) (rR 3) ((mul_one _).trans_le (aux_sym_3818 aux_sym_8744 aux_sym_6930 2 3))) (aux_sym_4729.AuxNs4961.aux_sym_2745 (aux_sym_6869 3) (a := 1) (by decide))).trans
      ((aux_sym_4729.aux_sym_5021.aux_sym_5572 aux_sym_8744 _).trans (aux_sym_3818 aux_sym_8744 aux_sym_6930 3 4))
    exact aux_le_lem_7784 v w this
  obtain ⟨η, hη, ρ, m, aux_sym_6506, β, ϱ, ψ, a, z, M, aux_sym_4713, sh, sβ, h_step_8442, aux_sym_6198, sz⟩ := aux_sym_1950 D _ J E r A P ϖ s col n (aux_sym_4729.aux_sym_5021.aux_lem_32202 (aux_sym_4729.aux_sym_5021.up aux_sym_8744 aux_sym_6930 0 4) pS.1)
    (sp.mono (aux_sym_4729.aux_sym_5021.up aux_sym_8744 aux_sym_6930 2 4)) (sc 4 (by decide)) (fun p u i => (aux_sym_2220 p u i).trans (Int.ofNat_le.2 (aux_sym_3818 aux_sym_8744 aux_sym_6930 2 4))) nb aux_sym_5952 cm F t.ws n1
  replace aux_sym_6506 := fun j (l : 4 < j) => aux_sym_6506.trans (aux_sym_3818 aux_sym_8744 aux_sym_6930 4 j l)
  have cs := fun j (l : 2 < j) => (Fintype.card_coe s).trans_le (sc j l)
  have aux_sym_2926 := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, aux_sym_1247⟩ := lv r A ϖ s col E η P.μ t.ws hη aux_sym_2926
  have aux_sym_10007 := fun j => (aux_sym_2405 r A ϖ s col E η P.μ t.ws hη aux_sym_2926 _ (aux_sym_6869 j) (rR j)).2.2
  replace aux_sym_7321 := fun I I' β π => aux_sym_7321 r A ϖ s col E η P.μ t.ws hη aux_sym_2926 _ I I' β π (aux_sym_6869 5) (rR 5) (sc 5 (by decide)) (sh.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 4 5))
  replace psi := psi r A ϖ s col E η P.μ t.ws hη aux_sym_2926
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : aux_sym_9930 s), aux_sym_6412 J E h ν (aux_decl_370 A ϖ s col univ) ρ β ϱ ψ a z n →
      aux_decl_474 E h ν (aux_decl_370 A ϖ s col univ) K K' → ∀ i, aux_sym_6412 J E h ν (aux_decl_370 A ϖ s col univ) (![ρ, aux_sym_4629 ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (aux_sym_9246 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', aux_sym_9204, h_step_37319, aux_sym_5336, -, aux_sym_3657, aux_sym_9236⟩ := aux_sym_7321 univ I' β₀ π t.aux_sym_1771
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.aux_sym_8374.1).2 _ _ K K' (fun i => (aux_sym_1247 _ _ _ t.aux_sym_1771 i (π i)).1) (aux_sym_5336 _ subset_rfl) aux_sym_3657 h_step_31792 aux_sym_879 aux_sym_2382
  have aux_sym_7035 := two ρ β K K' M (aux_sym_5336 _ subset_rfl)
  have ad : ∀ i, aux_sym_7833 (![ρ, aux_sym_4629 ρ K K'] i) (aux_sym_5955 (aux_sym_10408 s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (aux_sym_9246 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (aux_sym_7035 i)).2.1 (aux_decl_188 (aux_sym_10408 s (I' i) (π i))) fun p q => by
    rw [aux_decl_188, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have s2 := fun i => (of_matrix_linear_map_lem_4 aux_sym_8744 (aux_sym_4713.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 4 6)) (sβ.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 4 6)) (aux_sym_9204.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 5 6)) (h_step_37319.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 5 6)) i).imp
    (aux_sym_4729.aux_sym_5021.aux_sym_5292.mono (Function.iterate_add_apply Φ 2 6 aux_sym_6930).ge) (aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (Function.iterate_add_apply Φ 2 6 aux_sym_6930).ge)
  have h_step_55923 := fun k => h_step_9731.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (aux_sym_6869 5) (cs 5 (by decide)) (aux_sym_6506 5 (by decide)) (sβ.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 4 5))
    ((aux_sym_4713.2.2.2.2 k).mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 4 5)) (M.aux_sym_7793 k)
  have p1 := fun i => aux_sym_893 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (aux_sym_7035 i) _ _ _ _ N₀ _ (aux_sym_1247 _ _ _ t.aux_sym_1771 i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (aux_sym_6544 i) ((ho i).2 ▸ (aux_sym_1247 _ _ _ t.aux_sym_1771 i (π i)).2 o (ho i).1)
  obtain ⟨-, -, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := aux_sym_9246 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (aux_sym_5336 _ subset_rfl) (aux_sym_9236 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.aux_sym_9261
  have aux_sym_10678 : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.aux_sym_8751 o).imp fun _ => mem_filter.2)
  have sq := aux_lem_15454 aux_sym_8744 h_step_31792 aux_sym_5952 (aux_sym_4729.aux_sym_5021.aux_lem_32202 (aux_sym_4729.aux_sym_5021.up aux_sym_8744 aux_sym_6930 0 6) pS.1) (aux_sym_4713.2.1.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 4 6)) (aux_sym_6506 6 (by decide)) (fun k => aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 5 6) (h_step_55923 k))
    (trace_sum_eq_of_complex_lem hq J) ((ho 0).2.ge.trans ((card_filter_le _ _).trans (sc 6 (by decide)))) ((card_filter_le s fun m => wt A ϖ m o = 1).trans (sc 6 (by decide)))
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 aux_sym_10678 sq
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, aux_sym_816 (τ i) y = y → ∀ v ∈ D.pp y, aux_sym_816 (τ i) v = v →
      ((∑ k, v k • aux_sym_1372 (ϱ k)) ^ 2 * aux_sym_1372 (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 aux_sym_8753 v aux_sym_10939 u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 aux_sym_8753).2 v aux_sym_10939 u4), trace_sum_eq_of_complex_lem hq]
    push_cast
    ring⟩
  suffices S : ∀ i, ∃ H φ c y' t', aux_sym_4729.aux_sym_5021.AuxNs3941 (Ψ aux_sym_6930) D (τ i) H φ c ∧ aux_sym_4729.aux_sym_5021.AuxNs6845 (Ψ aux_sym_6930) H y' t' ∧ ∀ j, ∃ H' φ' c' e', aux_sym_4729.aux_sym_5021.AuxNs3941 (Ψ aux_sym_6930) H (t' j) H' φ' c' ∧
      e' * e i = e' ∧ (∀ b ∈ AuxNs4985 ϱ a φ, b * aux_sym_9701 e' = aux_sym_9701 e' * b) ∧ aux_sym_4729.aux_sym_5021.AuxNs6530 (Ψ aux_sym_6930) ϱ ψ a (aux_sym_816 φ y' + c) (φ * φ') e' from
   ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨⟨⟨c, ⟨⟨aux_sym_1323, aux_sym_1492, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, aux_sym_5952, fun i => (c.inv i).2.2.2, c.tr⟩, aux_sym_4257⟩, aux_sym_9620,
    fun i => (p1 i).2.1, g2, fun i => let ⟨H, φ, c, y', t', a, b, d⟩ := S i
      ⟨H, φ, c, y', t', a.1, b.1, fun j => let ⟨H', φ', c', e', u, v, w, x⟩ := d j; ⟨H', φ', c', e', u.1, v, w, x.1⟩⟩⟩,
    c, pS.mono (ge.aux_sym_333 aux_sym_6930 0), aux_sym_4713.2.1.mono (ex 4 (by decide)), fun i => aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (ex 8 (by decide)) (h_step_9731.1 _ _ _ _ _ _ _ _ (aux_sym_7035 i).aux_sym_8374.1 _ _ _ (s2 i).1 (ad i))⟩,
    ⟨(aux_sym_6506 5 (by decide)).trans (ge.aux_sym_333 aux_sym_6930 5), fun k => aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (ex 5 (by decide)) (h_step_55923 k), aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (ex 4 (by decide)) h_step_8442, aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (ex 4 (by decide)) aux_sym_6198, sz.mono (ex 4 (by decide)), fun i =>
      aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (ex 8 (by decide)) (h_step_9731.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (aux_sym_7035 i) _ _ _ (aux_sym_6869 8) (cs 8 (by decide)) (aux_sym_6506 8 (by decide)) (s2 i).2 (fun p q => by
        rw [aux_decl_188, diagonal_apply]
        split_ifs
        exacts [aux_sym_4729.aux_sym_5021.aux_lem_14744 (aux_sym_6869 8), aux_sym_4729.AuxNs924.aux_sym_738 (aux_sym_4729.aux_sym_5021.aux_sym_6691 (aux_sym_6869 8)), aux_sym_4729.AuxNs924.aux_sym_738 (aux_sym_4729.aux_sym_5021.aux_sym_6691 (aux_sym_6869 8))]) (he i))⟩, S⟩, aux_sym_4065, _, pr.1,
    aux_sym_4729.AuxNs924.aux_sym_8505 sq ((Function.iterate_add_apply Φ 8 6 aux_sym_6930).ge.trans (ge.aux_sym_333 aux_sym_6930 14)), pr.2⟩
  intro i
  have lv := (aux_sym_1247 _ _ _ t.aux_sym_1771 i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2', aux_sym_7098, aux_sym_9858, R, aux_sym_6686⟩ := sub _ _ _ _ _ _ _ _ (aux_sym_7035 i).aux_sym_8374.1 _ _ _ _ (s2 i).1 lv (aux_sym_10007 8 _ _ _ t.aux_sym_1771 i) (ad i) (c.inv i).1 (c.inv i).2.2.2 aux_sym_879
  obtain ⟨k, g, β', t1, t2⟩ := t.aux_sym_9570 i
  obtain ⟨G, G', aux_sym_6872, h_step_4794, aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := aux_sym_7321 _ _ β' 0 t1
  obtain ⟨u1, aux_sym_8753⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', aux_sym_3389, aux_sym_8407⟩ := aux_sym_8753 _ _ G G' (fun j => (aux_sym_1247 _ _ _ t1 j 0).1) (aux_sym_5336 _ subset_rfl) aux_sym_3657 s1.1.hom.1 aux_sym_7098 aux_sym_9858.aux_sym_6542
  obtain ⟨U', un⟩ := psi _ _ _ _ g (aux_sym_6869 11) (sc 11 (by decide)) (le_trans (by
    simpa using Fintype.card_le_of_injective g fun u v e => by_contra fun d => by
      have := congrFun (congrFun t2.aux_sym_1814.1 u) v
      rw [submatrix_apply, e, t.ws.two, CartanMatrix.A, of_apply, if_neg d] at this
      split_ifs at this <;> omega) (rR 11)) t2 (t1.sub 0).2
  rw [← Function.iterate_succ_apply' Φ] at un
  have aux_sym_4813 := fun j => (of_matrix_linear_map_lem_4 aux_sym_8744 (aux_sym_6686.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 8 10)) ((s2 i).2.mono (aux_sym_4729.aux_sym_5021.up aux_sym_8744 aux_sym_6930 8 10)) (aux_sym_6872.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 5 10))
    (h_step_4794.mono (aux_sym_3818 aux_sym_8744 aux_sym_6930 5 10)) j).imp (aux_sym_4729.aux_sym_5021.aux_sym_5292.mono (Function.iterate_add_apply Φ 2 10 aux_sym_6930).ge) (aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (Function.iterate_add_apply Φ 2 10 aux_sym_6930).ge)
  have M' := two _ _ G G' (aux_sym_7035 i) (aux_sym_5336 _ (subset_univ _))
  have aux_sym_7719 := he i
  generalize ![ρ, aux_sym_4629 ρ K K'] i = ρ at M' R u1 aux_sym_3389 aux_sym_8407 aux_sym_6686 aux_sym_4813
  generalize ![β, K' * β] i = β at M' aux_sym_7719 aux_sym_4813
  have aux_sym_2697 : ∀ j, aux_sym_4729.aux_sym_5021.aux_sym_5292 (Φ^[12] aux_sym_6930) E H J' (![ρ, aux_sym_4629 ρ G G'] j ∘ₗ (aux_sym_9701 φ).mulVecLin) := Fin.forall_fin_two.2 ⟨(aux_sym_4813 0).1, (aux_sym_4813 1).1⟩
  have all : ∀ j, aux_sym_3135 H J' E h ν (aux_decl_370 A ϖ s col (I' i)) (![ρ, aux_sym_4629 ρ G G'] j ∘ₗ (aux_sym_9701 φ).mulVecLin) ∧ aux_sym_7833 (![ρ, aux_sym_4629 ρ G G'] j ∘ₗ
      (aux_sym_9701 φ).mulVecLin) (aux_sym_5955 (aux_sym_10408 s (univ.image g) 0)) (τ' j) ∧ aux_sym_10910 (![β, G' * β] j) (aux_decl_188 (aux_sym_10408 s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, aux_sym_3389, aux_sym_7719⟩, u1 G G' (aux_sym_5336 _ subset_rfl), aux_sym_8407, ?_⟩
    have aux_sym_7635 := (aux_sym_5336 _ subset_rfl).inv.1
    show G' * β * aux_sym_9701 (e i) = aux_decl_188 (aux_sym_10408 s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * aux_sym_9701 (e i) = _ from aux_sym_7719, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← aux_sym_7635, ← mul_assoc, mul_assoc G', aux_sym_5555 _ lv.aux_sym_10448.2.2, ← mul_assoc,
      mul_eq_one_comm.1 aux_sym_7635, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1.mono (ex 8 (by decide)), ⟨c', aux_sym_9858.mono (ex 8 (by decide)), aux_sym_6686.2.1.mono (ex 8 (by decide)), fun j => aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (ex 12 (by decide))
    (h_step_9731.1 _ _ _ _ _ _ _ _ (all j).1 _ _ _ (aux_sym_2697 j) (all j).2.1)⟩, fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, aux_sym_2506, v1, -, -, -, R'', -⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ _ (aux_sym_2697 j) (aux_sym_1247 _ _ _ t1 j 0).1 (aux_sym_10007 12 _ _ _ t1 j) b (c'.inv j).1 (c'.inv j).2.2.2 aux_sym_7098
  obtain ⟨e', aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_3790 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) _ H H' φ (φ * φ') J' aux_sym_2506 _ _ _ U' (e i) (aux_sym_6869 12) (cs 12 (by decide)) (aux_sym_6506 12 (by decide)) (aux_sym_4813 j).2 R' (by
    rwa [show aux_sym_9701 (φ * φ') = aux_sym_9701 φ * aux_sym_9701 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1.mono (ex 12 (by decide)), aux_sym_3055, aux_sym_2416, s2'.symm ▸ aux_sym_9490.mono (ex 12 (by decide))⟩
end aux_sym_6671.aux_sym_5183
