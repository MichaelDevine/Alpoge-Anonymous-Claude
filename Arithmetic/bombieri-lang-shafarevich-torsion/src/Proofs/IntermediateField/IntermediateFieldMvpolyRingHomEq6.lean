import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly13
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs2381
open MvPolynomial Set
open Filter hiding map
open aux_sym_4033.aux_sym_7037 (Val auxDef_11332 aux_sym_9507 AuxNs153)
theorem aux_sym_323 {K L ι : Type} [Field K] [Field L] (φ : K →+* L) (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem aux_sym_6366 (wd : aux_sym_4033.aux_sym_7037.mvpolyEventuallyFilterDef_2) (grw : AuxNs2186.auxDef_9543) (aux_sym_5809 : AuxNs2186.auxDef_11003) (aux_sym_1916 : AuxNs2186.mvpolyAlgHomComplexDef_6) : AuxNs2186.algHomEventuallyFilterDef := by
  intro k K _ _ _ _ _ φ ι _ y s r η m f e top alg ⟨η', q, χ, A, B, i, D, top', aux_sym_4243, aux_sym_4779, h1, h2, h3, h4, h5, aux_sym_10106⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := aux_sym_4243.tb.isAlgebraic
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := ((eventually_all.2 fun o => aux_sym_10745 (top.ge (IntermediateField.mem_top (x := η' o)))).and ((eventually_all.2 fun o =>
    aux_sym_10745 (top'.ge (IntermediateField.mem_top (x := η o)))).and (eventually_all.2 fun j => aux_sym_7321 aux_sym_4243.dual (Algebra.IsAlgebraic.isAlgebraic (η (.inr j)))))).exists
  have cf := (aux_sym_1916 k K φ ι y).2 (Option (Fin r)) |>.2 e alg
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ.comp (algebraMap k K) := ⟨_, rfl⟩
  change ∀ᶠ n in atTop, aux_sym_5800 n (Sum.elim (φ.comp (algebraMap k K) ∘ y) (pre (φ.comp (algebraMap k K) ∘ e) n)) (φ ∘ η) m (φ f)
  rw [← hψ] at cf ⊢
  have qq : ∀ {σ : Type} [Fintype σ] {x : σ → K} {t : K}, (∃ P Q : MvPolynomial σ ℤ, aeval x P ≠ 0 ∧ aeval x Q = aeval x P * t) → ∀ᶠ n in atTop, auxDef_11332 n (φ ∘ x) (φ t) :=
    fun ⟨P, Q, a, b⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n h => ⟨_, (map_ne_zero φ).2 a, ⟨P, h.1, aux_sym_323 φ _ P⟩, Q, h.2, by rw [aux_sym_323, b, map_mul]⟩
  have rr : ∀ j, ∀ᶠ n in atTop, ∃ v : T → K, AuxNs153 n (φ ∘ aux_sym_822 T (η' ∘ some)) (φ (η (.inr j))) (φ ∘ Sum.elim v (D · (η (.inr j)))) := fun j => by
    obtain ⟨R, v, a, b, c⟩ := aux_sym_9222 j
    refine (wd _ R 0).2.1.mono fun n h => ⟨v, R, h, ?_⟩
    rw [show (fun o : Option _ => o.elim (φ (η (.inr j))) (φ ∘ aux_sym_822 T (η' ∘ some))) = φ ∘ fun o : Option _ => o.elim (η (.inr j)) (aux_sym_822 T (η' ∘ some)) from
      _root_.funext fun o => by cases o <;> rfl]
    simp only [aux_sym_323]
    exact ⟨by rw [a, map_zero], (map_ne_zero φ).2 b, fun o => by rw [Function.comp_apply, ← map_mul, ← map_add, c, map_zero]⟩
  have aux_sym_1895 : ∀ c, ∀ᶠ n in atTop, aux_sym_9507 n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ c) := fun c => (((grw k ι y c).2 e).2 (alg.isAlgebraic c)).mono fun n ⟨a, a0, v, z⟩ => by
    rw [show Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n) = ψ ∘ Sum.elim y (pre e n) from (Sum.comp_elim ψ _ _).symm]
    exact ⟨ψ ∘ a, fun o => a0 (_root_.funext fun l => (map_eq_zero ψ).1 (congrFun o l)), fun l => (v l).imp fun P p => ⟨p.1, (aux_sym_323 ψ _ P).trans (congrArg ψ p.2)⟩,
      by simpa only [map_sum, map_mul, map_pow, map_zero, Function.comp_apply] using congrArg ψ z⟩
  have ev : ∀ P, eval (φ ∘ η') (map ψ P) = φ (aeval η' P) := fun P => by rw [eval_map, aeval_def, eval₂_comp_left, hψ]
  have ir : Irreducible (map ψ χ) := by
    let _ := ψ.toAlgebra
    exact ((aux_sym_5809 k ℂ _).1 ‹_› χ).2 aux_sym_4779
  filter_upwards [eventually_ge_atTop T.card, aux_sym_1895 0, T.eventually_all.2 fun c _ => aux_sym_1895 c, eventually_all.2 fun o => aux_sym_1895 (q o), eventually_all.2 fun o => qq (t1 o),
    eventually_all.2 fun o => qq (t2 o), eventually_all.2 rr, cf χ, cf A, cf B] with n l a0 a1 a2 aux_sym_1323 aux_sym_1492 r1 c1 c2 aux_sym_10146
  obtain ⟨a, u, e1, e2⟩ := aux_sym_287 T l
  have g := fun (σ : Type) [Fintype σ] (x : σ → K) t => (grw ℂ _ (φ ∘ aux_sym_822 T x) t).1 _ (Sum.elim (ψ ∘ a) (φ ∘ x)) (u.sumMap (.refl σ)) n n le_rfl
    (_root_.funext (Sum.forall.2 ⟨fun t => (congrArg ψ (e1 t)).trans (by rw [hψ]; rfl), fun _ => rfl⟩))
  refine ⟨ψ ∘ a, φ ∘ η', ψ ∘ q, map ψ χ, map ψ A, map ψ B, i, fun i j => φ (D i (η (.inr j))), fun l => (e2 l).elim (fun o => by rw [Function.comp_apply, o]; exact a0) (a1 _),
    fun o => ⟨a2 o, (g _ η _).2.1 (aux_sym_1323 o)⟩, fun o => (g _ η' _).2.1 (aux_sym_1492 o), c1, c2, aux_sym_10146, ir, by rw [ev, h1, map_zero], by rw [← map_eval, h2, map_zero],
    by rw [pderiv_map, ← map_eval]; exact (map_ne_zero ψ).2 h3, by rw [← map_eval]; exact (map_ne_zero ψ).2 h4, (congrArg ψ h5).trans (map_zero ψ), fun j => ?_, ?_⟩
  · obtain ⟨v, h⟩ := r1 j
    obtain ⟨w, b, h⟩ := (g _ (η' ∘ some) _).2.2.2 _ h
    refine ⟨w ∘ .inl, ?_⟩
    rw [show Sum.elim (w ∘ .inl) (fun i => φ (D i (η (.inr j)))) = w from _root_.funext (Sum.forall.2 ⟨fun _ => rfl, fun i => (congrFun b (.inr i)).symm⟩)]
    exact h
  · rw [ev, ev, aux_sym_10106, map_mul, map_mul, map_mul, map_pow, AuxNs5267.aux_sym_2504.J.aux_sym_7980, φ.map_det]
    rfl
end AuxNs2186.AuxNs2381
