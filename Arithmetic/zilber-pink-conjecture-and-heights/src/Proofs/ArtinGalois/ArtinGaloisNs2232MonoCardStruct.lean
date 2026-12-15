import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.ArtinGalois.MatrixLinearNs192CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs2232
open MatrixLinearNs2372 MvPolynomial Finset ArtinGaloisNs298 CoreArithmeticNs1418 CoreArithmeticNs1418.U.ArtinGaloisNs3128
open OptimalSubvarieties.MatrixLinearNs192 (core_arithmetic_eq_lem_10620)
variable {P κ : Type} [Fintype κ] {Y : Set P} {θ : P → κ → ℂ} {𝒯 : Finset (Finset κ)} {PolynomialRingsNs272 : Set P → Prop} {V : Set P}

def MonoCardStruct : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 PolynomialRingsNs272 b f, F.ArtinGaloisNs80 X θ 𝒯 → F.Subvariety X (F.polynomial_rings_iff_lem_218 θ) X → PureShimuraBounds.ContainsSpecialLinear b →
  Fintype.card κ ≤ b → ArtinGaloisNs3186 θ (F.dim X (F.polynomial_rings_iff_lem_218 θ) X) b X → Monotone f → (∀ x, PureShimuraBounds.A 1 x ≤ f x) → IsMvpolyPolyExistsPred126 X θ PolynomialRingsNs272 f →
    IsPolynomialRingsEqPred334 X θ PolynomialRingsNs272 fun δ => f^[3 * b + 9] (δ + b)
omit [Fintype κ] in
theorem mono_card_le_lem {ω ω' : ℕ} (h : IsNcardAbsLePred30 Y θ PolynomialRingsNs272 ω V) (l : ω ≤ ω') : IsNcardAbsLePred30 Y θ PolynomialRingsNs272 ω' V :=
  ⟨h.1, h.2.1.trans l, fun W o => A.ArtinGaloisNs3186.mono (h.2.2 W o) l⟩
theorem artin_galois_eq_of_mono_card_lem (fx : SchemesCurvesNs450) (hM : F.ArtinGaloisNs80 Y θ 𝒯) (submoduleDef_184 : F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) Y) {b : ℕ} {f : ℕ → ℕ} (hb : ContainsSpecialLinear b) (hn : Fintype.card κ ≤ b)
    (hd : ArtinGaloisNs3186 θ (F.dim Y (F.polynomial_rings_iff_lem_218 θ) Y) b Y) (f1 : Monotone f) (linear_recurrence_eq_lem_96 : ∀ x, x ≤ f x) (core_arithmetic_ne_zero_lem_632 : IsMvpolyPolyExistsPred126 Y θ PolynomialRingsNs272 f) :
    IsPolynomialRingsEqPred334 Y θ PolynomialRingsNs272 fun δ => (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) := by
  rintro δ V ⟨𝒢, g1, hV⟩
  beta_reduce
  have hE := A.card_prop_lem_70 fx hM submoduleDef_184 (Nat.add_le_add_right hn 2) (A.ArtinGaloisNs3186.mono hd (Nat.le_add_right b 2))
  have mvpoly_poly_eq_lem_1986 : (b + 2) ^ A.IsCoreArithmeticLePred110 (Fintype.card κ) + 1 ≤ E 1 b := matrix_linear_prop_of_surj_lem_4 hb (Le.add (Le.pow (Le.add (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14)
    (Le.mul (Le.pow .abelian_heights_le_lem_14 (Le.mul (Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14) (Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14))) (Le.pow (Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14))) .abelian_heights_le_lem_14)
  generalize (b + 2) ^ A.IsCoreArithmeticLePred110 (Fintype.card κ) = b₀ at hE mvpoly_poly_eq_lem_1986
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn
  have h_log_le_hyp_674 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (matrix_linear_le_lem_1746 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (core_arithmetic_le_lem_4468 1 x).trans (linear_recurrence_eq_lem_96 _)
  have polynomial_rings_eq_lem_4406 := core_arithmetic_le_lem_4468 1 b
  have u := abelian_heights_le_lem_14 hb hn h_log_le_hyp_674 f2 (polynomial_rings_eq_lem_4406.trans (Nat.le_add_left _ δ))
  have matrix_linear_eq_lem_4104 : 65536 ≤ b := hb
  have sY : ∀ W, F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W → W ⊆ Y := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun W (h : F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W) => cone_2 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, ArtinGaloisNs1714.ArtinGaloisNs2186 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 polynomial_rings_le_lem_1128 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, polynomial_rings_le_lem_1128 W h l⟩⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := ArtinGaloisNs1714.polynomial_rings_eq_lem_3236 (ArtinGaloisNs1714.mvpoly_poly_coeff_exists_lem_8 ArtinGaloisNs1714.ArtinGaloisNs688 ArtinGaloisNs1714.SchemesCurvesNs494) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W}) (by omega) (by omega) h_log_le_hyp_674 f2 (Set.forall_mem_image.2 witt_subspace_eq_lem_336) fun d p hd hp hR => by
      by_cases ex : ∃ W, F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ex
      obtain ⟨τ, hτ⟩ := abelianHeightsDef_260.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := coreArithmeticDef_22 fx hM hE (mvpoly_poly_eq_lem_1986.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ abelianHeightsDef_260 hτ) complexAnalyticDef_38.le
        (matrix_linear_ne_zero_lem_334 _ abelianHeightsDef_260)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩, ⟨σ, s1, s2⟩, witt_subspace_eq_lem_2272⟩ := core_arithmetic_ne_zero_lem_632 _ V' v1 (A.ArtinGaloisNs3186.mono (core_arithmetic_eq_lem_10620 v3) (core_arithmetic_le_lem_4468 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k linear_recurrence_eq_lem_500).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (linear_recurrence_eq_lem_500.totalDegree_le.trans linear_recurrence_eq_lem_486)) (by omega) fun W h l => (matrix_linear_ne_zero_lem_334 W h Θ k linear_recurrence_eq_lem_500).2 ?_
        have c1 : W ⊆ V' := artin_galois_subset_of_mvpoly_poly_lem v1.1 h.1.1 fun Q k a b => (matrix_linear_ne_zero_lem_334 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine witt_subspace_eq_lem_2272 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (core_arithmetic_le_lem_5160 (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact (v2 P k linear_recurrence_eq_lem_500).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (linear_recurrence_eq_lem_500.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (matrix_linear_ne_zero_lem_334 W h P k linear_recurrence_eq_lem_500).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) W → F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) W' → ConvexMeasureNs74 θ e r W → ConvexMeasureNs74 θ e r W' → W = W' := fun a b c d =>
    (artin_galois_subset_of_mvpoly_poly_lem b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (artin_galois_subset_of_mvpoly_poly_lem a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W} := fun W h W' h' z => eq h.1 h'.1 (matrix_linear_ne_zero_lem_334 W h) (z ▸ matrix_linear_ne_zero_lem_334 W' h')
  have core_arithmetic_eq_lem_20322 : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (core_arithmetic_le_lem_4468 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u core_arithmetic_eq_lem_20322 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := coreArithmeticDef_22 fx hM hE (mvpoly_poly_eq_lem_1986.trans ((Nat.le_add_left _ _).trans core_arithmetic_eq_lem_20322)) e (witt_subspace_eq_lem_336 W h) (ArtinGaloisNs1714.R.artin_galois_prop_of_mvpoly_poly_lem_350
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_linear_le_lem_2088 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (matrix_linear_ne_zero_lem_334 W h)
  · exact absurd (a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (matrix_linear_ne_zero_lem_334 W h) v2
    exact core_arithmetic_eq_lem_10620 v3

theorem artin_galois_eq_lem_7748 (fx : SchemesCurvesNs450) : MonoCardStruct := fun P κ _ Y θ 𝒯 PolynomialRingsNs272 b f hM submoduleDef_184 hb hn hd f1 f2 core_arithmetic_ne_zero_lem_632 δ V c => by
  have linear_recurrence_eq_lem_96 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f2 x)
  have matrix_linear_eq_lem_4104 : 65536 ≤ b := hb
  have e : ∀ x, b ≤ x → E 1 x ≤ f x := fun x l => (core_arithmetic_le_lem_6708 (by omega) (by omega)).trans (f2 x)
  have it : ∀ k x, x ≤ f^[k] x := Function.id_le_iterate_of_id_le linear_recurrence_eq_lem_96
  have u : ∀ k x y, x ≤ y → b ≤ y → (fun e => E 1 (f (E 1 e)))^[k] x ≤ f^[3 * k] y := fun k => by
    induction k with
    | zero => exact fun _ _ l _ => l
    | succ k ih =>
      intro x y l l'
      rw [Nat.mul_succ, Function.iterate_add_apply f, Function.iterate_succ_apply]
      exact ih _ _ ((matrix_linear_le_lem_1746 1 (f1 ((matrix_linear_le_lem_1746 1 l).trans (e y l')))).trans (e _ (l'.trans (it 2 y)))) (l'.trans (it 3 y))
  refine mono_card_le_lem (artin_galois_eq_of_mono_card_lem fx hM submoduleDef_184 hb hn hd f1 linear_recurrence_eq_lem_96 core_arithmetic_ne_zero_lem_632 δ V c) ((u _ _ (f^[3] (δ + b)) ?_ (le_add_self.trans (it 3 _))).trans_eq
    (Function.iterate_add_apply f _ 3 _).symm)
  have l : b ≤ f (δ + b) := le_add_self.trans (linear_recurrence_eq_lem_96 _)
  have h : Le 99 (f (δ + b)) (δ + E 1 b) := Le.add (.coreArithmeticDef_56 (le_self_add.trans (linear_recurrence_eq_lem_96 _))) (.coreArithmeticDef_56 ((e b le_rfl).trans (f1 le_add_self)))
  exact (matrix_linear_prop_of_surj_lem_4 (le_trans matrix_linear_eq_lem_4104 l) h).trans ((e _ l).trans (linear_recurrence_eq_lem_96 _))
theorem mvpoly_poly_exists_lem_270 (fx : SchemesCurvesNs450) (hM : F.ArtinGaloisNs80 Y θ 𝒯) (h : F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) V) : ∃ ω, ArtinGaloisNs3186 θ (F.dim Y (F.polynomial_rings_iff_lem_218 θ) V) ω V := by
  classical
  suffices ∀ c : Fin (F.dim Y (F.polynomial_rings_iff_lem_218 θ) V + 2) → κ, ∃ k, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0 by
    choose k Q a b c using this
    exact ⟨univ.sup k, fun i => ⟨Q i, a i, ⟨⟨k i, le_sup (mem_univ i), b i⟩, fun _ => trivial⟩, c i⟩⟩
  intro c
  by_cases z : ∃ p ∈ V, θ p (c 0) ≠ 0
  swap
  · exact ⟨1, X 0, X_ne_zero 0, isHomogeneous_X ℂ 0, fun p m => (eval_X _).trans (by_contra fun n => z ⟨p, m, n⟩)⟩
  obtain ⟨Q, i⟩ := not_forall.1 fun i : F.MatrixLinearNs2376 (F.mvpolyPolyIdealDef_66 θ (c 0) V) (c ∘ Fin.succ) => Nat.not_succ_le_self _
    ((((fx.val_fld_2068 κ _ (((fx.val_fld_1576 _ _ Y θ 𝒯 hM).2 (c 0)).1 V h z).1).1 _).2 ⟨_, i⟩).trans ((fx.val_fld_4112 _ _ Y θ 𝒯 hM).2 V _ h z).ge)
  obtain ⟨i, n⟩ := Classical.not_imp.1 i
  refine ⟨_, artinGaloisDef_8 0 (rename Fin.succ Q), fun e => n (MvPolynomial.funext fun x => ?_), tot_deg_eq_of_mvpoly_poly_lem_8 _ _, mvpoly_poly_sum_eq_zero_lem_12 (θ := fun p => θ p ∘ c)
    (mem_vanishingIdeal_iff.2 (Set.forall_mem_image.2 fun p m => ?_))⟩
  · have := (artin_galois_iff_of_mvpoly_poly_lem_14 (c₀ := 0) (rename Fin.succ Q) (y := Fin.cons 1 x) one_ne_zero).1 (by rw [e, map_zero])
    rw [aeval_rename] at this
    exact ((congrArg (eval · Q) (_root_.funext fun i => (div_one (x i)).symm)).trans this).trans (map_zero _).symm
  · have := mem_vanishingIdeal_iff.1 i _ ⟨p, m, rfl⟩
    rw [aeval_rename] at this ⊢
    exact this
theorem artin_galois_exists_of_abs_lem_4 (fx : SchemesCurvesNs450) (hM : F.ArtinGaloisNs80 Y θ 𝒯) (h : {W | F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W}.Finite) : ∃ ω, IsNcardAbsLePred30 Y θ PolynomialRingsNs272 ω V := by
  choose! ω d using fun W (o : F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W) => mvpoly_poly_exists_lem_270 fx hM o.1
  obtain ⟨b, l⟩ := (h.image ω).bddAbove
  exact ⟨_ + b, h, le_self_add, fun W o => A.ArtinGaloisNs3186.mono (d W o) ((l ⟨W, o, rfl⟩).trans le_add_self)⟩
theorem abs_finite_lem_6 (fx : SchemesCurvesNs450) (hM : F.ArtinGaloisNs80 Y θ 𝒯) (z : F.IsAbsEqPred30 Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272) (h : F.Closed2 Y (F.polynomial_rings_iff_lem_218 θ) V) :
    {W | F.Optimal Y (F.polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W}.Finite := by
  obtain ⟨-, polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := fx.val_fld_2810 _ _ _ (fx.val_fld_4112 _ _ Y θ 𝒯 hM).1
  obtain ⟨f, e⟩ := polynomial_rings_not_lem_24 V h
  refine (f.biUnion fun Z m => z Z m.1.1).subset fun W o => ?_
  obtain ⟨Z, m, s⟩ := (convexMeasureDef_106 _ f fun Z m => m.1.1.1).2 W o.1 (o.2.1.trans e.le)
  exact Set.mem_biUnion m ⟨o.1, s, fun W' a b c => o.2.2 W' a b (c.trans m.1.2)⟩
end MixedShimuraBounds.ArtinGaloisNs2232
