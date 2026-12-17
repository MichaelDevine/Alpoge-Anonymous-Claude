import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.Polynomial.PolySubmoduleIdealEq3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1902
open aux_sym_4504
open Ideal.Quotient (mk mk_surjective)

variable {p : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
theorem aux_sym_4565 (el : aux_sym_8539) (hp : p.Prime) (h : AuxNs4262 p S) {η : R →+* S} (e : AuxNs2954 p η) : aux_sym_10258 p η :=
  of_ideal_ring_hom_lem_3 fun B _ c => el p R S B η hp h e _ c (Ideal.mem_span_singleton_self _)

theorem of_ring_hom_lem_200 {η : R →+* S} {q : S →+* K} (s : Function.Surjective q) (k : RingHom.ker q = aux_sym_6695 p S) {f : R ⧸ aux_sym_6695 p R →+* K} (e : f.Etale)
    (c : q.comp η = f.comp (mk _)) : AuxNs2954 p η :=
  ring_hom_eq_lem_51 mk_surjective mk_surjective rfl s mk_surjective (k.trans Ideal.mk_ker.symm) ⟨f, e, c.symm⟩

theorem up (el : aux_sym_8539) (ex : aux_sym_9697) (hp : p.Prime) (h : AuxNs4262 p R) {φ : R →+* R} (l : Lift p φ) {f : R ⧸ aux_sym_6695 p R →+* K} (e : f.Etale) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : R →+* T) (q : T →+* K), aux_sym_8272 p φ ψ i ∧ Function.Surjective q ∧
      RingHom.ker q = aux_sym_6695 p T ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨T, _, i, q, pa, s, k, c⟩ := ex p R K f h.1 e
  obtain ⟨ψ, a, b⟩ := aux_sym_18 hp (aux_sym_4565 el hp pa (of_ring_hom_lem_200 s k e c)) s k pa.2 l
  exact ⟨T, _, ψ, i, q, ⟨pa, k ▸ RingHom.ker_isMaximal_of_surjective q s, a, b, of_ring_hom_lem_200 s k e c⟩, s, k, c⟩

theorem aux_sym_4978 (el : aux_sym_8539) (ex : aux_sym_9697) : auxDef_7272 := by
  refine ⟨fun p R S O _ _ _ η hp pa aux_sym_4369 φ x Q o hq h => ?_, fun p O S _ _ φ ψ i u hp o a h => ?_⟩
  · have := o.2.1
    let := Ideal.Quotient.field (aux_sym_6695 p O)
    obtain ⟨f, e, c⟩ := id aux_sym_4369
    have aux_sym_4128 : RingHom.ker ((mk (aux_sym_6695 p O)).comp x) = (aux_sym_6695 p O).comap x := by rw [← RingHom.comap_ker, Ideal.mk_ker]
    obtain ⟨K, _, i₀, y₀, e₀, c₀, rfl⟩ := ring_hom_eq_of_ideal_comap_lem_2 e c ((mk (aux_sym_6695 p O)).comp x) Q (h.trans aux_sym_4128.symm) (fun _ u => aux_sym_4128.ge (aux_lem_410 x u))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [← map_natCast η]; exact h.ge (aux_lem_410 x (Ideal.mem_span_singleton_self _))))
    obtain ⟨T, _, ψ, i, q, u, s, k, d⟩ := up el ex hp o.1 o.2.2.1 e₀
    obtain ⟨y, ⟨rfl, y2⟩, -⟩ := aux_sym_4565 el hp pa aux_sym_4369 q s k u.1.2 (i.comp x) y₀ (by rw [c₀, ← RingHom.comp_assoc, ← d]; rfl)
    exact ⟨T, _, ψ, i, y, u, y2, by rw [← k, RingHom.comap_ker]⟩
  have := o.2.1
  have := a.2.1
  let := Ideal.Quotient.field (aux_sym_6695 p O)
  let := Ideal.Quotient.field (aux_sym_6695 p S)
  refine aux_decl_209 i o.1.2.toIsPrecomplete (by rw [map_natCast]; exact a.1.2.toIsHausdorff) {u | ∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T),
    aux_sym_8272 p ψ χ γ → aux_sym_8272 p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u} (fun ⟨u, h⟩ => ?_) ⟨u, h⟩
  obtain ⟨f, e, c⟩ := a.2.2.2.2
  have l := aux_sym_4565 el hp a.1 a.2.2.2.2
  obtain ⟨b, hb⟩ : mk _ u ∈ f.range := by
    by_contra n
    obtain ⟨K, _, i₀, y₀, e₁, e₂, c₀, ne⟩ := aux_sym_105 e n
    obtain ⟨T, _, χ, γ, q, v, s, k, d⟩ := up el ex hp a.1 a.2.2.1 e₁
    obtain ⟨γ', ⟨g1, g2⟩, -⟩ := l q s k v.1.2 (γ.comp i) (y₀.comp (mk _)) (by
      rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, c₀, RingHom.comp_assoc, c, ← RingHom.comp_assoc, ← d]; rfl)
    have w : (χ.comp γ').comp i = (γ'.comp ψ).comp i := by
      rw [RingHom.comp_assoc, g2, ← RingHom.comp_assoc, v.2.2.2.1, RingHom.comp_assoc, RingHom.comp_assoc, a.2.2.2.1,
        ← RingHom.comp_assoc, ← RingHom.comp_assoc, g2]
    exact ne ((RingHom.congr_fun d u).symm.trans ((congrArg q (h T χ γ γ' v
      ⟨v.1, v.2.1, v.2.2.1, aux_sym_1126 l v.1.2 a.2.2.1 v.2.2.1 w, of_ring_hom_lem_200 s k e₂ g1⟩ g2.symm)).trans (RingHom.congr_fun g1 u)))
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hb.symm.trans (RingHom.congr_fun c b)))
  refine ⟨b, ⟨v, fun T _ χ γ γ' g g' t => g.1.1.left ?_⟩, by rw [map_natCast]; exact eq_add_of_sub_eq' aux_sym_6589⟩
  have t1 := congrArg γ aux_sym_6589
  have t2 := congrArg γ' aux_sym_6589
  have aux_sym_9222 : γ (i b) = γ' (i b) := RingHom.congr_fun t b
  simp only [map_sub, map_mul, map_natCast] at t1 t2
  change (p : T) * _ = p * _
  rw [← t1, ← t2, aux_sym_9222, h T χ γ γ' g g' t]

end aux_sym_6671.aux_sym_6390.aux_sym_1902
