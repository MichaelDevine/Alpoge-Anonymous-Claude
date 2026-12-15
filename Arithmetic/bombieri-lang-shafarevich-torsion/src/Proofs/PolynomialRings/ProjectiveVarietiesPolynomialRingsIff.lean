import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.PolynomialRingsNs1892Hom
set_option autoImplicit false

namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces
namespace PolynomialRingsNs1892
variable {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) {D : σ → Derivation k K K}

theorem polynomial_rings_iff_lem_218 {z : σ → K} (h : UniformBounds.ArtinGaloisNs1316 z D) : UniformBounds.ArtinGaloisNs1316 (z ∘ ε) (D ∘ ε) :=
  ⟨h.fg, (isTranscendenceBasis_equiv ε).2 h.tb, fun a b => (h.dual (ε a) (ε b)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩

theorem tac_step_4 {m : ℕ} {g : K} (h : UniformBounds.ArtinGaloisNs636 D m (fun _ => 1) g) : UniformBounds.ArtinGaloisNs636 (D ∘ ε) m (fun _ => 1) g := fun O o => by
  obtain ⟨u, a, b⟩ := h O o
  have e : MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 (D ∘ ε) (u ∘ ε) = MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D u := Matrix.det_submatrix_equiv_self ε (Matrix.of fun a b => D a (u b))
  exact ⟨u ∘ ε, fun i => a _, by rw [e]; exact b⟩

theorem on {N d : ℕ} {J : Type} {G : J → CombinatoricsGraphNs8 N k} {x : Fin N → K} (hG : ∀ j, (G j).IsHomogeneous d) (h : ArtinGaloisNs1996 G x) : ArtinGaloisNs2186 (gen G) (algebraMap k K) x := by
  have le : gen G ≤ RingHom.ker (aeval x : CombinatoricsGraphNs8 N k →ₐ[k] K) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (h.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩)
  exact ⟨h.1, fun f m => le m⟩
end PolynomialRingsNs1892
open PolynomialRingsNs1892

theorem polynomial_rings_eq_lem_3446 : CoreArithmeticNs14 → CoreArithmeticStruct16 → PolynomialRingsStruct264 → IsPolynomialRingsNeZeroPred34 → Integral → IsArtinGaloisExistsPred524 := by
  intro o _ linear_recurrence_exists_of_matrix_lem_4 cs int N n d E R J _ _ _ _ _ G l S x D hG pt a b e γ a0 matrix_linear_eq_lem_4104 matrix_linear_le_lem_2338 can
  obtain ⟨e₀, u, u0, hu⟩ := o.reg N E J G (fun _ => d) hG
  have polynomial_rings_eq_lem_3886 : IsIdealExistsPred80 e₀ (gen (complexAnalyticDef_134 (RingHom.id E) G)) := hu E (RingHom.id E) u0
  rw [show complexAnalyticDef_134 (RingHom.id E) G = G from _root_.funext fun j => map_id (G j)] at polynomial_rings_eq_lem_3886
  refine ⟨e₀, fun k hk g hg => ?_⟩
  have h_step_hyp_38630 : UniformBounds.ArtinGaloisNs1316 (Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2)) (D ∘ expDef_4 n) := by
    have := polynomial_rings_iff_lem_218 (expDef_4 n) pt.frame
    rwa [show (x ∘ S) ∘ expDef_4 n = Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2) from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have top : IntermediateField.adjoin E (Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range fun u : Unit × Fin N => x u.2) = ⊤ :=
    top_le_iff.1 (pt.top.ge.trans (IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨((), i), rfl⟩)))
  obtain ⟨t, P, hP⟩ := core_arithmetic_le_lem_6802 (E := E) (x := x) (z := g * aeval x (artinGaloisDef_1432 γ l S) ^ k) (k := b * k) fun l' n0 => by
    have := mvpoly_poly_exists_lem_126 pt.one pt.top n0
    have s : Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => x i / x l')) := cs N _ d E R J G x l' hG matrix_linear_le_lem_2338 pt.generic n0
    have := linear_recurrence_exists_of_matrix_lem_4 E (Algebra.adjoin E (Set.range fun i => x i / x l'))
    refine convex_measure_mem_lem_12 _ fun O hO => matrix_linear_exists_of_poly_lem O a0 ?_
    have q := int N n d a b e 0 (a * k) E E R J Empty Unit (algebraMap E R) G γ l S Empty.elim Fin.elim0 (fun _ => x) (D ∘ expDef_4 n) g hG can
      (fun _ => ⟨on hG pt.generic, pt.one⟩) (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) top h_step_hyp_38630 (tac_step_4 (expDef_4 n) hg) O (fun _ => l')
      (fun c => hO _ (Subalgebra.algebraMap_mem _ c)) (fun i => i.elim0) fun _ => ⟨n0, fun j => hO _ (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    rw [Fintype.prod_unique, ← aeval_def] at q
    rw [mul_div_assoc, pow_mul, ← div_pow, mul_pow, ← pow_mul, mul_comm k a]
    exact q
  obtain ⟨f, f1, f2⟩ := (polynomial_rings_eq_lem_3886 (b * k) (hk.le.trans (Nat.le_mul_of_pos_left k matrix_linear_eq_lem_4104))).2 t P (fun i => (hP i).1) fun i j =>
    (pt.generic.2 _ _ (((isHomogeneous_X_pow j t).mul (hP i).1).sub ((isHomogeneous_X_pow i t).mul (hP j).1))).2 (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, (hP i).2, (hP j).2]
      ring)
  refine ⟨f, f1, ?_⟩
  have z := (pt.generic.2 _ _ ((hP l).1.sub ((isHomogeneous_X_pow l t).mul f1))).1 (f2 l)
  rw [map_sub, map_mul, map_pow, aeval_X, (hP l).2, pt.one, one_pow, one_mul, one_mul] at z
  exact (sub_eq_zero.1 z).symm

end ProjectiveVarieties
