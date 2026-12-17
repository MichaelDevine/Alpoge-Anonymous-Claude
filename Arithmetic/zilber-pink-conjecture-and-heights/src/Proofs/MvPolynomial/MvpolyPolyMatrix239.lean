import Proofs.Derivation.DerivationMvpolyPolyEq48
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.Matrix.MatrixDetIdealLe6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1455
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 auxDef_12172 aux_sym_3127 AuxNs2220)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N k : ℕ} {a a' : aux_sym_9729 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (aux_sym_5046 D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : aux_sym_5046 e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : aux_sym_5046 e.s.N S)
variable {ι ι' c x x' Γ}
open MvPowerSeries in
theorem aux_lem_8807 (aux_sym_7314 : auxDef_6781) : polyRingHomEvalDef_4 := fun D 𝒞 g _ => (aux_lem_2426 g.hH.1).aux_lem_508 fun c h => ⟨h.1, by
  rintro p _ e rfl l M aux_sym_3979 a m a' m' N κ
  have := (e.fld_1150.phi _ a m).1
  have := a.aux_sym_7045
  have := aux_sym_94 a.aux_sym_6746
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, normDef_41 (3 * M) (aux_sym_4055 p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.fld_1150.tg M aux_sym_3979 a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := aux_decl_80 ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.aux_sym_6746.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := complex_eq_lem_486 (k := k) t
  obtain ⟨z, -, aux_sym_7014, aux_sym_619, rfl⟩ := (T.aux_sym_8060 _ _ c').2 ⟨α, (aux_sym_205 (aux_lem_24013 aux_sym_3979) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : AuxNs307 (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp aux_sym_7014.symm, congrArg e.w.V.subtype.comp aux_sym_619.symm, c2.symm, (Nat.cast_ne_zero.2 aux_decl_168.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact aux_sym_9398 o' t1 t⟩
  have v := @aux_sym_7754 e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, AuxNs307 (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := aux_sym_302 T ((h.2 p _ aux_decl_168 l (aux_sym_10933.aux_sym_6537 e.toAuxStruct242)).2 _ _ a.aux_sym_7045 (Ideal.mem_span_singleton_self _)) m m'
      (aux_sym_5200.aux_sym_287 (aux_sym_7314.2 p e.toLoc).2.1) f fl (derivationDef (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((eq_of_derivation_ring_hom_lem_32 s _ (derivationDef (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩
end aux_sym_6671.aux_sym_6390.aux_sym_1455
