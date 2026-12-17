import Proofs.MvPolynomial.MvpolyMatrixIdealNeZero
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero5
import Proofs.MvPolynomial.MvpolyMatrixSubgroup13
import Proofs.General.AuxLemmas1528
import Proofs.Matrix.MatrixDetSubmodule68
import Proofs.MvPolynomial.MvpolyMatrixLinearMap27
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs5875.aux_sym_8996
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 AuxNs1671.aux_sym_1764 Set Filter MvPolynomial
open aux_sym_3620 (AuxNs781)
theorem aux_lem_19406 (n δ : ℕ) : {χ : aux_sym_3583 n ℚ | aux_sym_4554 δ χ}.Finite := Finite.pi' fun _ => (((finite_Icc (-δ : ℤ) δ).prod (finite_le_nat δ)).preimage
  (f := fun q : ℚ => (q.num, q.den)) fun _ _ _ _ e => Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).subset
    fun q (u : q.num.natAbs ≤ δ ∧ q.den ≤ δ) => ⟨⟨show _ ≤ q.num by omega, show q.num ≤ _ by omega⟩, u.2⟩
theorem aux_lem_7269 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) (t : auxDef_6380) (lc : compactDef_2) (aux_sym_3558 : AuxNs3028) (aux_sym_1524 : auxDef_11238) (ch : auxDef_6503) (aux_sym_9054 : auxDef_4243) (fx : auxDef_13417) (im : linearMapComplexNormDef)
    (he : aux_sym_4729.K.mvpolyMatrixSubmoduleDef_3) : auxDef_1155 := fun n D μ₀ h₀ g r B 𝔲 e M κ _ θ Γ lm gp => by
  obtain ⟨M0, aux_sym_7414, ⟨c, h_step_4764, aux_sym_1573⟩, h_step_6179, b⟩ := lm.aux_sym_5807
  obtain ⟨𝒯, aux_sym_5355⟩ := lm.mod
  obtain ⟨B₀, k₀, χ₀, E, K⟩ := AuxNs30.aux_sym_110 y.cone ch aux_sym_1524 h₀
  have top : aux_sym_108 D μ₀ ⊤ = aux_sym_94 D μ₀ := Set.ext fun μ => and_iff_left (aux_sym_6671.L.aux_sym_4674.2 fun _ => trivial)
  obtain ⟨ad, -, aux_sym_8790⟩ := (aux_sym_3558 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have aux_sym_10648 : aux_sym_5787 (e.aux_sym_6587 ⊤) (e.σ μ₀) := ⟨ad.1.aux_sym_9307 a.l, aux_sym_6671.L.aux_lem_4423 ad.2⟩
  obtain ⟨G, Φ, π, aux_sym_7426⟩ := aux_sym_3431 a y d t lc (aux_sym_10669 a).aux_sym_4350 M0 aux_sym_7414 aux_sym_10648
  have aux_sym_8367 := (lm.alg _ _ aux_sym_10648).1
  rw [aux_sym_8790, top] at aux_sym_7426 aux_sym_8367
  have X := fun μ m => aux_sym_7426.im.2 ⟨μ, m, rfl⟩
  have sp : ∀ δ, ∀ᶠ c in atTop, ∀ F ∈ complexFinsetSumDef_3 D.aux_decl_417 μ₀ Γ δ, ∀ p ∈ aux_sym_94 D μ₀, F p ≠ 0 → ∃ P, AuxNs781 univ c P ∧
      eval (aux_sym_2838 (aux_sym_2832.co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ ∈ aux_sym_94 D μ₀, F μ = 0 → eval (aux_sym_2838 (aux_sym_2832.co M) θ (e.σ μ)) P = 0 := fun δ =>
    ((eventually_all_finite (finite_le_nat δ)).2 fun k _ => (aux_lem_19406 n δ).toFinset.powerset.eventually_all.2 fun s _ =>
      complex_eventually_ne_zero_lem_4 aux_sym_1524 fx im h₀ e a y aux_sym_9054 gp aux_sym_1573 b k s aux_sym_7426 (fun R => ⟨_, fun σ μ ν _ _ N u v w => (he ℂ σ μ ν (R + 65536) N le_add_self (le_add_right u)
        (le_add_right v) fun i j => le_add_right (w i j)).1⟩) (aux_sym_10669 a) M0 aux_sym_5355 aux_sym_8367).mono fun c u F ⟨k, l, s, f, f1, f2⟩ p m z =>
      let ⟨F', v⟩ := K.ex p m
      (u k l s (Finset.mem_powerset.2 fun χ o => (Finite.mem_toFinset _).2 (f1 χ o).1) f (fun χ o => ⟨(f1 χ o).2.1.1, (f1 χ o).2.1.2,
        (f1 χ o).2.1.3, (f1 χ o).2.1.4, (f1 χ o).2.1.5⟩) p F' v (mt (f2 p F' v).2 z)).imp fun P w => ⟨w.1, w.2.1, fun μ m z =>
          let ⟨F', v⟩ := K.ex μ m; w.2.2 μ F' v ((f2 μ F' v).1 z)⟩
  obtain ⟨T₀, s₀, z₀⟩ := aux_sym_8367.1
  choose k Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun f : T₀ => s₀ f.2
  obtain ⟨T, q⟩ := of_mvpoly_lem_79 Q
  have aux_sym_874 : ∀ {c P}, AuxNs781 univ c P → ∀ μ ∈ aux_sym_94 D μ₀, ∀ z ∈ aux_sym_1032 M {e.σ μ},
      (eval (aux_sym_2838 (aux_sym_2832.co M) θ z) P = 0 ↔ eval (aux_sym_2838 (aux_sym_2832.co M) θ (e.σ μ)) P = 0) := fun ⟨⟨_, _, h⟩, h'⟩ μ m z u =>
    aux_sym_2832.aux_lem_28813 ⟨_, _, h, h', rfl⟩ (aux_lem_12755 y (a.b.aux_sym_9596 g r M c h_step_4764 aux_sym_1573) b (X μ m) u).1
  choose N h using fun δ => eventually_atTop.1 (((sp δ).and (T.eventually_all.2 fun j _ => eventually_ge_atTop (k j))).and
    (aux_sym_2698 K gp.1 (Θ := fun μ => aux_sym_2838 (aux_sym_2832.co M) θ (e.σ μ)) (fun i => ⟨_, ((aux_sym_2591.aux_lem_14992 aux_sym_1524 h₀ e a y M i.1).mul
      (aux_sym_2591.aux_lem_18085 aux_sym_1524 h₀ e a y (b.aux_sym_5811 i.2))).aux_lem_87 aux_sym_1524 h₀⟩) (fun μ m => aux_sym_5355.ne _ (X μ m)) (fun γ u μ m => (aux_lem_12755 y (a.b.aux_sym_9596 g r M c h_step_4764 aux_sym_1573) b (X μ m)
        ((gp.2.2 μ m _ (aux_lem_13783 (F := 0) (gp.1.1 γ u) m).1).1.2 ⟨γ, u, 0, zero_mem _, by rw [aux_sym_6671.L.aux_eq_zero_lem_1359, add_zero, mul_one]⟩)).1)
          (H := aux_sym_4554) (fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)) (fun c F u p m z => (sp c).exists.elim fun _ v => (v F u p m z).imp fun _ => And.right) δ))
  refine ⟨partialSups N, (partialSups N).monotone, fun δ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h δ _ (le_partialSups N δ)
  refine ⟨fun V ⟨S, s, w⟩ => ?_, fun Z ⟨𝒢, s, w⟩ => ⟨{F ∈ complexFinsetSumDef_3 D.aux_decl_417 μ₀ Γ _ | ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ Z → F μ = 0}, fun _ u => u.1,
    Set.ext fun p => and_congr_right fun m => ⟨fun u F v => v.2 p m u, fun u => w.ge ⟨X p m, fun P v => by_contra fun z =>
      let ⟨F, i, j, l⟩ := h3 P (s P v) p m z; j (u F ⟨i, fun μ m o => l μ m ((w.le o).2 P v)⟩)⟩⟩⟩⟩
  have o := fun z (u : z ∈ aux_sym_1032 M (e.σ '' V)) => z₀.le (aux_subset_lem_64 (image_mono fun μ m => (w.le m).1) u)
  refine ⟨{P | AuxNs781 univ _ P ∧ ∀ z ∈ aux_sym_1032 M (e.σ '' V), eval (aux_sym_2838 (aux_sym_2832.co M) θ z) P = 0}, fun _ u => u.1, Set.ext fun z =>
    ⟨fun u => ⟨(o z u).1, fun P v => v.2 z u⟩, fun ⟨m, u⟩ => ?_⟩⟩
  obtain ⟨γ, i, β, j, _, ⟨p, m', rfl⟩, l⟩ := z₀.ge ⟨m, fun f v => by_contra fun x =>
    let ⟨j, aux_sym_7167, aux_sym_4350⟩ := q _ ⟨f, v⟩ ((congrFun (aux_sym_4257 ⟨f, v⟩) z).symm.trans_ne x)
    aux_sym_4350 (u _ ⟨⟨⟨_, h2 j aux_sym_7167, aux_sym_1323 j⟩, aux_sym_1492 j⟩, fun z v => (congrFun (aux_sym_4257 j) z).symm.trans ((o z v).2 _ j.2)⟩)⟩
  refine ⟨γ, i, β, j, _, ⟨p, w.ge ⟨m', fun F v => by_contra fun x => ?_⟩, rfl⟩, l⟩
  obtain ⟨P, p1, p2, aux_sym_838⟩ := h1 F (s v) p m' x
  refine p2 ((aux_sym_874 p1 p m' z ⟨γ, i, β, j, _, rfl, l⟩).1 (u P ⟨p1, ?_⟩))
  rintro z ⟨γ, i, β, j, _, ⟨μ, m, rfl⟩, l⟩
  exact (aux_sym_874 p1 μ (w.le m).1 z ⟨γ, i, β, j, _, rfl, l⟩).2 (aux_sym_838 μ (w.le m).1 ((w.le m).2 F v))
end AuxNs5875.aux_sym_8996
