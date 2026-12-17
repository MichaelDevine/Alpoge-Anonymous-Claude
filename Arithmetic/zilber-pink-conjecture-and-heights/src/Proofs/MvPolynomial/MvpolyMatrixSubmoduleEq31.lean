import Proofs.MvPolynomial.MvpolyMatrixSubmodule83
import Proofs.MvPolynomial.MvpolyMatrixSubmodule67
import Proofs.General.AuxLeLemmas205

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3964
open Matrix Complex aux_sym_9078 Filter Topology Metric MvPolynomial aux_sym_2832.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open AuxNs893 (auxDef_5027 mvpolyComplexDistDef_10 AuxNs34 aux_sym_9622 auxDef_9242 finsetCardDef_3)
open AuxNs893.S (ad aux_sym_6979 aux_lem_17724)
open aux_sym_3620 (E aux_sym_6058 Le)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

theorem aux_eq_lem_7111 {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (T : aux_sym_3628 (g + r)) :
    (fun i => eval (co M T) (monomial (D.α i) (1 : ℂ))) = D.θ T := funext fun i => by rw [AuxNs462.θ, aux_eq_lem_481]
theorem complex_lem_164 (G : AuxStruct184) (l : aux_sym_3875) (X : aux_sym_2832.B.aux_sym_190) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {R δ : ℕ}
    (d1 : ∀ i, (D.α i).degree ≤ R) {V : Set (aux_sym_3628 (g + r))} (hV : aux_sym_3620.AuxNs6792 (aux_sym_10858 g r) D.θ Set.univ R V) {γ : aux_sym_5458 (g + r)}
    (hγ : AuxNs3229 γ) (Z : aux_sym_4509 g r M 𝔲) (d2 : ∀ i, (Z.β' i).degree ≤ δ) (d3 : R * R ≤ δ) :
    ∃ (β : Type) (f : β → MvPolynomial (aux_sym_3063 g r M) ℂ), (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧
      ∀ T ∈ aux_sym_10858 g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ aux_sym_47 γ.1 '' V ∩ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, aux_sym_6544⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k aux_sym_5336 aux_sym_5555 using fun P : 𝒢 => (h1 P.1 P.2).1
  have hh : ∀ P : 𝒢, (bind₁ (fun i => monomial (D.α i) (1 : ℂ)) P.1).IsHomogeneous (n * k P) := fun P => by
    rw [← aeval_eq_bind₁]
    exact (aux_sym_5555 P).aeval _ fun i => isHomogeneous_monomial 1 (aux_sym_6544 i)
  choose f f1 f2 using fun P : 𝒢 => X.mvpoly_complex_iff_lem_5 hM hd (aux_lem_7420 l hγ) (hh P)
  refine ⟨_, Sum.elim f fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, ?_, fun T hT => ?_⟩
  · rintro (P | i)
    exacts [⟨_, (Nat.mul_le_mul n1 (aux_sym_5336 P)).trans d3, f1 P⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  have e := aux_sym_3653 G l (aux_lem_7420 l hγ) hT
  rw [inv_inv] at e
  have aux_sym_2616 : ∀ P, eval (co M T) (f P) = 0 ↔ eval (D.θ (aux_sym_47 γ⁻¹.1 T)) P.1 = 0 := fun P => by
    rw [f2 P T hT, eval_eq_lem_132, aux_eq_lem_7111]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, aux_sym_2832.C.eval_eq_of_complex_lem_14, one_mul, sub_eq_zero, aux_sym_2616]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨aux_sym_47 γ⁻¹.1 T, ⟨aux_sym_9938 G l (aux_lem_7420 l hγ) hT, fun P c => a ⟨P, c⟩⟩, e⟩, hT, funext b⟩
  · rintro ⟨⟨T', a, rfl⟩, b⟩
    refine ⟨fun P => ?_, congrFun b.2⟩
    rw [aux_sym_3653 G l hγ a.1]
    exact a.2 P.1 P.2

theorem aux_sym_5219 {R : ℕ} (hR : aux_sym_6058 R) : (0 : ℝ) < 1 / E 1 R :=
  one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 1)))
theorem aux_sym_3014 (G : AuxStruct184) (l : aux_sym_3875) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) {R : ℕ} (hR : aux_sym_6058 R) (h : g ≤ R) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    ∃ γ : aux_sym_5458 (g + r), AuxNs3229 γ ∧ auxDef_5027 (aux_sym_47 γ.1 T) ∧ auxDef_12497 (1 / E 1 R) (aux_sym_47 γ.1 T) :=
  (aux_sym_2832.aux_sym_6390.aux_lem_24070 G.f.fld_1768 l.aux_sym_1008 l.fld_164 l.fld_558 aux_sym_1009 hT).imp fun _ a => ⟨a.1, a.2, a.2.1, aux_lem_17362 (aux_sym_5219 hR)
    (one_div_le_one_div_of_le (by unfold aux_sym_9078.N.aux_sym_27; positivity) (Nat.cast_le.2 (aux_lem_17724 hR h))) ((aux_sym_1009 g).2 _ a.2.2.1), a.2.2.2⟩
theorem aux_lt_lem_1161 {n : ℕ} (U : Set (AuxNs196 n ℂ)) (T : aux_sym_3628 n) : aux_sym_5170 U T < 4 * (n * n) + 1 ∧ aux_sym_10299 U T < 4 * (n * n) + 1 := by
  have aux_sym_6612 : aux_sym_5170 U T ≤ n * n := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : aux_sym_10299 U T ≤ 4 * (n * n) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  omega
theorem aux_sym_266 {R N : ℕ} (h : 1 ≤ N) : N + R ≤ (1 + R) * N := by nlinarith
theorem aux_le_lem_4481 (R m : ℕ) {N : ℕ} (h : 1 ≤ N) : ((1 + R) * N + 2) ^ m ≤ ((R + 3) * N) ^ (m + 1) :=
  (Nat.pow_le_pow_left (by nlinarith) m).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h) m.le_succ)
theorem aux_le_lem_9302 (R N m : ℕ) {e : ℕ} (h : 0 < e) : ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) ≤
    (R + 3 : ℕ) * (N : ℝ) ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (m + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h))).trans_eq (Real.rpow_one _)) (by positivity)
theorem aux_le_lem_2729 {R n M i x r e m c B ι : ℕ} (hR : aux_sym_6058 R) (hn : n ≤ R + R) (hM : M ≤ R) (hi : i ≤ R) (hr : r ≤ R)
    (hx : x ≤ r * r + 1) (he : e ≤ R) (hm : m ≤ E 11 R) (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hB : B = 4 * (n * n) + 1)
    (hι : ι = (n + n) * (n + n) * ((n + n) * (n + n))) : c * i ^ x * (B * B) *
      aux_sym_2706 ι (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R * (R + 3) ≤ E 30 R := by
  rw [aux_sym_2706]
  have mu := @AuxNs893.S.aux_sym_255
  have A : ∀ {k a}, a ≤ R → Le 0 (E k R) a := fun a => .aux_decl_256 (aux_sym_3620.aux_sym_8093 _ a)
  have n1 : ∀ {k}, Le 0 (E k R) 1 := .aux_sym_373
  have aux_sym_1186 : ∀ {k}, Le 0 (E k R) 3 := .aux_sym_373
  have aux_sym_9071 : ∀ {k}, Le 0 (E k R) 4 := .aux_sym_373
  have cn : ∀ {k}, Le 1 (E k R) n := (ad (A le_rfl) (A le_rfl)).aux_sym_224 hn
  have aux_sym_519 : ∀ {k}, Le 4 (E k R) B := ((ad (mu aux_sym_9071 (mu cn cn)) n1).aux_sym_224 hB.le).mono (by norm_num)
  have ci : Le 4 (E 11 R) ι := ((mu (mu (ad cn cn) (ad cn cn)) (mu (ad cn cn) (ad cn cn))).aux_sym_224 hι.le).mono (by norm_num)
  have aux_sym_1123 := ((aux_sym_3620.aux_le_lem_2757 (aux_sym_3620.aux_sym_302 hR ((ad ci (Le.aux_sym_373 (j := 0) (a := 40))).mono (by norm_num))) _).trans
    (aux_sym_3620.aux_lem_19385 _ (aux_sym_3620.aux_sym_302 hR ((ad (ad (ad (ad (ad (mu (A le_rfl) (A le_rfl)) (mu aux_sym_9071 (A hM))) (mu (ad (ad aux_sym_519 aux_sym_519) n1) aux_sym_1186))
      (mu (ad (Le.aux_decl_256 (j := 0) hm) n1) (A he))) ci) (Le.aux_decl_256 (j := 0) (aux_sym_3620.aux_le_lem_9176 (show 9 ≤ 11 by norm_num) R))).mono
        (by norm_num))))).trans (aux_sym_3620.aux_eq_lem_13095 12 R).ge
  have aux_sym_822 : Le 2 (E 13 R) x := (ad (mu (A hr) (A hr)) n1).aux_sym_224 hx
  have cg : Le 6 (E 13 R) c := ((mu (A hi).aux_lem_357 (aux_sym_6979 (mu aux_sym_9071 (A hM)) (mu aux_sym_822 (A hi)))).aux_sym_224 hc).mono (by norm_num)
  exact (aux_sym_3620.aux_sym_302 hR ((mu (mu (mu (mu cg (aux_sym_6979 (A hi) aux_sym_822)) (mu aux_sym_519 aux_sym_519)) (Le.aux_decl_256 (j := 0) aux_sym_1123)) (ad (A le_rfl) aux_sym_1186)).mono
    (by norm_num))).trans (aux_sym_3620.aux_le_lem_9176 (by norm_num) R)

attribute [local irreducible] aux_sym_2706

theorem aux_lem_20872 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (aux_sym_7426 : auxDef_9242) (cn : mvpolyComplexDistDef_10) {κ₁ κ₂ κ₃ : ℕ} (al : schemeFinrankDef_2 κ₁)
    (ju : complexDistDef_22 κ₂) (aux_sym_7230 : auxDef_547 κ₃) (ms : traceSubmoduleComplexDef_2) (hκ : κ₁ ≤ 7 ∧ κ₂ ≤ 7 ∧ κ₃ ≤ 7 := by norm_num) : finsetCardDef_3 :=
    fun g M lv r 𝔲 D R aux_sym_8806 g₁ r₁ e V gg rr e0 aux_sym_3783 cut s hs' n N S aux_sym_10678 h1 h2 h3 => by
  classical
  have aux_sym_6523 : AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨aux_sym_8806, -, f2, aux_sym_7584⟩ := aux_sym_8806
  have hg := (aux_sym_7426 g M aux_sym_6523).good
  obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_7426 g M aux_sym_6523).pure.1.1.le
  have hR : aux_sym_6058 R := lv.aux_decl_868.mono (m1.trans aux_sym_8806.1)
  have aux_sym_533 : g ≤ R := le_self_add.trans aux_sym_8806.2
  have rR : r ≤ R := le_add_self.trans aux_sym_8806.2
  have aux_sym_7689 : R + R ≤ E 1 R := aux_sym_3620.aux_sym_10407 hR (Le.add (.aux_decl_256 le_rfl) (.aux_decl_256 le_rfl))
  have ha := al g M (lv.mono hκ.1 le_rfl)
  replace ju := ju g M (lv.mono hκ.2.1 le_rfl)
  replace aux_sym_7230 := aux_sym_7230 g M (lv.mono hκ.2.2 le_rfl)
  have hV : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V := cut.aux_decl_184 subset_rfl
  have hd : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.aux_sym_5190.2.1
  have X := aux_decl_285 G l b
  have aux_sym_9404 := b.aux_sym_9596 g r M _ _ hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨Γ, h_step_42444, hΓ⟩ := X.finset_card_le_lem_61 (g := g) (r := r) lv.1 hd
  have s2 := (b.fld_1274 g r M _ _ hg 𝔲 D).2
  choose Z₀ aux_sym_7014 aux_sym_619 using aux_sym_2832.C.aux_ne_zero_lem_415 (g := g) (M := M) D.symm
  have aux_sym_1524 := aux_iff_lem_524 (g := g) G l D.symm aux_sym_7584 g₁ r₁
  obtain ⟨m, aux_sym_6506, ms⟩ : ∃ m ≤ E 11 R, submoduleComplexDef (g₁ + g) (r₁ + r) (1 / E 1 R) m := by
    obtain ⟨m, a1, a2⟩ := ms (g₁ + g) (r₁ + r) _ (aux_sym_5219 hR) (E 1 R) (hR.E 1) ((Nat.add_le_add (gg.trans aux_sym_533) aux_sym_533).trans aux_sym_7689)
      ((Nat.add_le_add (rr.trans rR) rR).trans aux_sym_7689) (by rw [one_div, inv_inv])
    refine ⟨m, a1.trans_eq (aux_sym_3620.aux_eq_lem_9873 10 1 R), fun 𝔥 T N a b c => ?_⟩
    obtain ⟨H, _, d1, d2, -⟩ := a2 𝔥 T N a b c
    exact ⟨H, fun k i j => (d1 k i j).1, d2⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 4 * ((g₁ + g + (r₁ + r)) * (g₁ + g + (r₁ + r))) + 1 := ⟨_, rfl⟩
  have hB : ∀ U (T : aux_sym_3628 (g₁ + g + (r₁ + r))), aux_sym_5170 U T < B ∧ aux_sym_10299 U T < B := eB ▸ aux_lt_lem_1161
  have h_step_20903 : ∀ γ : Γ.filter AuxNs3229, AuxNs3229 γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z aux_sym_2634 aux_sym_5944 using fun (γ : Γ.filter AuxNs3229) (o : aux_sym_6554 r → aux_sym_6119 g M) => eq_of_finset_lem_46 G l X lv.1 hd aux_sym_9404 (Z₀ o) (h_step_20903 γ)
  obtain ⟨γ₁, r1, -, r2⟩ := aux_sym_3014 G l aux_sym_1009 hR (gg.trans aux_sym_533) hs'
  obtain ⟨K, hK⟩ : ∃ K, K = aux_sym_2706 (Fintype.card (aux_sym_2727 (g₁ + g + (r₁ + r)))) (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R :=
    ⟨_, rfl⟩
  have nu : Fintype.card ((Γ.filter AuxNs3229 × (aux_sym_6554 r → aux_sym_6119 g M)) × Fin B × Fin B) * K * (R + 3) ≤ E 30 R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun (α := aux_sym_6554 r), hK]
    exact aux_le_lem_2729 hR (by have := aux_sym_8806.2; omega) (m1.trans aux_sym_8806.1) (by simpa [two_mul] using aux_sym_1112.trans aux_sym_8806.1) rR (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) aux_sym_3783 aux_sym_6506
      ((Finset.card_filter_le _ _).trans (h_step_42444.trans_eq (by rw [Fintype.card_prod]))) eB
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin])
  replace h3 : (∑ _ : (Γ.filter AuxNs3229 × (aux_sym_6554 r → aux_sym_6119 g M)) × Fin B × Fin B, (K : ℝ)) *
      ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) < S.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (aux_le_lem_9302 R N m e0) (Nat.cast_nonneg _)).trans ?_) h3
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 nu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  clear nu eB h_step_42444
  obtain ⟨x, S', t1, t2, aux_sym_9222⟩ := aux_sym_6291 (β := (Γ.filter AuxNs3229 × (aux_sym_6554 r → aux_sym_6119 g M)) × Fin B × Fin B) (fun _ => (K : ℝ)) (fun x p => ∃ q ∈ aux_sym_10858 g r, aux_sym_5591 (D.θ p) (D.θ q) ∧ aux_sym_47 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).AuxStruct4 ∧
      (auxDef_5027 (aux_sym_47 x.1.1.1.1 q) ∧ auxDef_12497 (1 / E 1 R) (aux_sym_47 x.1.1.1.1 q)) ∧ aux_sym_47 x.1.1.1.1 q ∈ aux_sym_47 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.aux_sym_3558 (D.aux_sym_251 (aux_sym_47 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, aux_sym_7570 𝔥 (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 x.1.1.1.1 q)) ∧ aux_sym_1601 𝔥 ((1 + R) * N) ∧
        aux_sym_5170 (aux_sym_13 𝔥) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 x.1.1.1.1 q)) = x.2.1 ∧ aux_sym_10299 (aux_sym_13 𝔥) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔥 (aux_sym_2836 (aux_sym_47 γ₁.1 s) T) → T ∈ D.aux_sym_251 (aux_sym_47 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, aux_sym_6438, aux_sym_6135⟩ := h1 p hp
    have m := aux_sym_4359 hV a1
    choose o ho using (aux_sym_9404.off p m).2
    obtain ⟨aux_sym_5404, -, -, _, -, aux_sym_9087⟩ := s2 _ p (aux_sym_619 o p m ho)
    obtain ⟨-, n1, -, aux_sym_6544⟩ := ((l.fld_1691 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ : ∃ q ∈ aux_sym_179 (aux_decl_215 g 𝔲) p, q ∈ (Z₀ o).Z :=
      ⟨_, aux_sym_6544.ge ⟨_, (aux_sym_9087.self_of_nhdsWithin m).1, rfl⟩, (aux_sym_9087.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := aux_sym_3014 G l aux_sym_1009 hR aux_sym_533 aux_sym_1323.1
    obtain ⟨γ', aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := hΓ γ g1
    have aux_sym_4651 := aux_sym_9938 G l (aux_sym_9218 l aux_sym_1654) aux_sym_1323.1
    have aux_sym_421 : aux_sym_47 γ'.1 (aux_sym_47 (γ'⁻¹ * γ).1 q) = aux_sym_47 γ.1 q := by
      rw [← aux_sym_10662 G l (aux_sym_9218 l aux_sym_1654) aux_sym_10718 aux_sym_1323.1, mul_inv_cancel_left]
    have aux_sym_9160 := (D.sep p m _ aux_sym_4651).2 ⟨_, aux_sym_1654, q, aux_sym_1323, rfl⟩
    have aux_sym_712 := aux_sym_5944 ⟨γ', Finset.mem_filter.2 ⟨aux_sym_8244, aux_sym_10718⟩⟩ o _ aux_sym_1654 q ⟨aux_sym_5404 aux_sym_1323, aux_sym_1492⟩
    rw [mul_inv_cancel_left] at aux_sym_712
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.aux_sym_251 (aux_sym_47 γ.1 q) = aux_sym_47 γ.1 '' D.aux_sym_251 p := by
      rw [((aux_sym_7230 r 𝔲 D V hV q aux_sym_1323.1).2 γ g1).2.1, ((aux_sym_7230 r 𝔲 D V hV p m).1 q aux_sym_1323.1 ((D.sep p m q aux_sym_1323.1).2 (aux_mem_lem_2483 _ aux_sym_1323))).1]
    obtain ⟨h_step_11544, d1, d2⟩ := aux_sym_1524 𝔥 _ N a3 aux_sym_6438
    obtain ⟨δ, d3, -, aux_sym_5663⟩ := (l.fld_172 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨h_step_36609, aux_sym_6133⟩ := aux_exists_lem_379 G δ h_step_11544
    have aux_sym_7310 := (d2 s hs' q aux_sym_1323.1).2 ⟨p, ((l.fld_256 g r _ p n1).2.1 q aux_sym_1323).2.1.ge (aux_mem_lem_1481 _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨aux_sym_8244, aux_sym_10718⟩⟩, o), ⟨_, (hB (aux_sym_13 h_step_36609) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 γ.1 q))).1⟩,
      ⟨_, (hB (aux_sym_13 h_step_36609) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 γ.1 q))).2⟩), _, aux_sym_4651, aux_sym_9160, ?_⟩
    rw [aux_sym_421, e1]
    refine ⟨aux_sym_712.1, g2, ⟨⟨_, aux_lem_14402 hV a1 aux_sym_4651 aux_sym_9160, aux_sym_421⟩, aux_sym_712.2⟩, (eq_of_finset_lem_261 G b hg D g1 cl).2.2.trans a2, h_step_36609,
      aux_sym_5663 s hs' q aux_sym_1323.1 ▸ ((aux_lem_4573 G l d3 aux_sym_6133).2.2 _ aux_sym_7310.1).2.1 aux_sym_7310, aux_lem_21235 ((aux_lem_4573 G l d3 aux_sym_6133).1 _ d1) (aux_sym_266 aux_sym_10678), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := aux_sym_9938 G l (aux_lem_7420 l g1) hT
    have f2 := aux_sym_3653 G l (aux_lem_7420 l g1) hT
    rw [inv_inv] at f2
    have aux_sym_2616 := ((aux_lem_4573 G l (aux_lem_7420 l d3) (aux_lem_2776 δ aux_sym_6133)).2.2 _ h.1).2.1 h
    rw [← f2, ← aux_sym_5663 s hs' _ f1, aux_sym_3653 G l d3 (((l.fld_172 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at aux_sym_2616
    obtain ⟨T', aux_sym_9157, aux_sym_3991⟩ := (d2 s hs' _ f1).1 aux_sym_2616
    exact ⟨_, aux_lem_14402 cl (aux_sym_6135 T' aux_sym_9157.1 aux_sym_3991) f1 (aux_lem_7253 ((D.sep _ f1 _ aux_sym_9157.1).2 (aux_mem_lem_2483 _ aux_sym_9157))), f2⟩) h3
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 using t2
  obtain ⟨β, f, aux_sym_2616, aux_sym_9157⟩ := complex_lem_164 G l X lv.1 hd D f2 cut (h_step_20903 x.1.1) (Z x.1.1 x.1.2) (δ := R * R + 4 * M + (B + B + 1) * 3)
    (fun i => ((aux_sym_2634 _ _ i).trans (by rw [aux_sym_7014, mul_one])).trans_le (le_add_self.trans le_self_add)) (le_self_add.trans le_self_add)
  subst hK
  obtain ⟨T, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := complex_dist_ne_of_mvpoly_lem G l cn aux_sym_6523 aux_sym_8806 (ha r 𝔲 D) aux_sym_2616 aux_sym_9157 ms (Nat.mul_pos m.succ_pos e0)
    ((Nat.mul_le_mul_right 3 (Nat.succ_le_succ (Nat.add_le_add x.2.1.2.le x.2.2.2.le))).trans le_add_self) r2
    (Nat.cast_le.2 (aux_le_lem_4481 R m aux_sym_10678)) (S := S'.image fun p => aux_sym_47 x.1.1.1.1 (q p))
    (Finset.forall_mem_image.2 aux_sym_9620) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := aux_sym_1492 p hp
        obtain ⟨a', a2, a3⟩ := aux_lem_7253 (aux_sym_1492 p' hp')
        rw [← aux_sym_3653 G l (h_step_20903 x.1.1) (aux_sym_1323 p' hp'), ← show _ = aux_sym_47 _ (q p') from e, aux_sym_3653 G l (h_step_20903 x.1.1) (aux_sym_1323 p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((aux_sym_7230 r 𝔲 D V hV p (aux_sym_4359 hV (h1 p (t1 hp)).1)).1 _ (aux_sym_1323 p hp) (aux_sym_1492 p hp)).2 (((aux_sym_7230 r 𝔲 D V hV _ (aux_sym_1323 p hp)).2
    _ (h_step_20903 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (eq_of_finset_lem_261 G b hg D (h_step_20903 x.1.1) hV).1 aux_sym_8753 (e ▸ aux_sym_4257 p hp) aux_sym_10939 u4 h_step_45198))⟩

end aux_sym_2832.aux_sym_3964
