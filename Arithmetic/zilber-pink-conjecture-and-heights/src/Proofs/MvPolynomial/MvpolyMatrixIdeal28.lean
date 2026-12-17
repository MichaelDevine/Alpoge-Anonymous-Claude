import Proofs.MvPolynomial.MvpolyMatrixIdeal38
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHomLt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G AuxStruct242 aux_sym_8465)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : aux_sym_5046 n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : AuxStruct76 n m R} {U J : aux_sym_8950 p W m}
theorem aux_lem_30679 (h : aux_sym_5566.localRingSubringFinsetDef) (h' : aux_sym_5566.localRingRingHomSubringDef) (ex : aux_sym_9697) (el : aux_sym_8539) (aux_sym_10091 : aux_sym_8415) (cl : ringHomDef_80) (e1 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) (fb : derivationIdealRingHomDef) : ringHomDef_56 :=
    fun n l H s => by
  obtain ⟨c, c0, κ, aux_sym_4565⟩ := aux_lt_lem_427 h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U aux_sym_8840 h_step_45741 I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, aux_lem_10675⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, aux_eq_lem_13814 σ⟩, aux_lem_10675⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U aux_sym_8840 h_step_45741).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], AuxNs4262 p T → aux_sym_8465 H T := fun P => (κ.aux_sym_9587 _ (of_prime_lem_152 hp hc (aux_sym_211 P))).1
  obtain ⟨u, aux_sym_1524, -, h_step_37178⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := ring_hom_exists_of_prime_lem ex el hp hc κ aux_sym_4565 U.pad I.ok.1.pad.2 aux_sym_1524 (hu u h_step_37178) k
  let V : aux_sym_8950 p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ of_ring_hom_lem_223 U.aux_sym_4369 b.aux_sym_4369⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V aux_sym_8840
  obtain ⟨η, h_step_25330, hη⟩ := aux_decl_110 hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, aux_sym_6786, aux_sym_6198, ub⟩ := loc η
  have hm' : aux_sym_10576 U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have aux_sym_3453 : I'.c.φ.comp π = π.comp ψ := eq_of_ring_hom_prime_lem_5 el hp b.pad b.aux_sym_4369 J.pad b.aux_sym_4565 I'.ok.1.pad.2 b.aux_sym_1126 φ'
  have aux_sym_6690 : ringHomSubringDef H (g.map π) := ⟨aux_lem_16091 b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := aux_lem_4806 aux_sym_3453 b.eq
  obtain ⟨I₁, x₁, e₁⟩ := aux_sym_288 aux_sym_7858 aux_sym_8840 (γ J.pad) w I' (of_ring_hom_lem_48 (of_ring_hom_lem_48 aux_sym_1524 i) π) (by rw [G', h_step_37178, Matrix.map_mul, eq_of_ring_hom_lem_222]; rfl)
    (of_ring_hom_lem_48 b.aut π) aux_sym_6690 sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (of_ring_hom_lem_17 π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f h_step_32873 h_step_4978 ⟨v, aux_sym_7835, aux_sym_7136, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := aux_sym_6786 y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π h_step_25330).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := aux_sym_6198 (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U aux_sym_8840).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := aux_sym_9066 Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.aux_sym_625 F f z
    have := aux_sym_874 z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := det_lem_27 (of_ring_hom_lem_48 (aux_iff_lem_1595.2 h_step_32873.1) φ)
    have aux_sym_1371 := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ aux_sym_3805 (aux_lem_100 (aux_decl_667 h_step_4978 φ) d)
      (cm ▸ aux_sym_3805 (aux_sym_3805 aux_lem_18061 (aux_lem_24115 aux_sym_7835)) h_step_4978))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (of_ring_hom_lem_92 f₀ y aux_sym_1371)
    have aux_sym_1889 := aux_lem_10691 I.fr.1 y
    have de := det_lem_27 (aux_iff_lem_1595.2 aux_sym_1889.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', ringHomSubringDef H θ' ∧ AuxNs6441 H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, aux_lem_2273 h_step_32873 (aux_lem_14983 (γ P) aux_sym_1889),
      aux_sym_3805 h_step_4978 (aux_lem_100 (aux_decl_667 I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : AuxNs4985 φ (aux_sym_2935 p H μ A * u.map y) (aux_sym_2935 p H μ A * v) θ := aux_eq_lem_3120 de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← eq_of_ring_hom_lem_166 aux_sym_1371.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, h_step_37178, Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_222, mul_assoc (θ.map φ)])
    have h_step_27163 : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) θ := ⟨i'.1, aux_sym_6447 w P (of_ring_hom_lem_48 aux_sym_1524 y) aux_sym_7835 f' c₁⟩
    rw [AuxNs4985, ← mul_assoc, ← aux_eq_lem_6141 (of_ring_hom_lem_48 h_step_27163 φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, aux_sym_619⟩, aux_sym_9717⟩ := b.un A φ y θ P l aux_sym_1371.symm h_step_27163 aux_lem_10675 (by
      rw [← aux_eq_lem_12943 P.1 c₁]; simpa only [one_mul] using aux_lem_31598 aux_sym_7136 (aux_lem_22314 (g := θ)))
    obtain ⟨t, rfl, aux_sym_8463⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := aux_sym_9066 M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (mem_of_ideal_lem_29 P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (eq_of_ring_hom_lem_192 aux_sym_619 p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact aux_lem_31598 aux_sym_619 aux_lem_22314⟩, fun t' ⟨aux_sym_2778, y2⟩ => aux_sym_8463 _ (aux_sym_9717 _ ⟨aux_sym_2778, ?_⟩)⟩
    rw [ev, aux_sym_2778] at y2
    exact of_det_lem_5 de y2
  · obtain ⟨f, hf, t⟩ := aux_sym_105 el aux_sym_10091 hc κ aux_sym_8840 σ ((aux_sym_7858 p W m U aux_sym_8840).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (of_ring_hom_lem_48 b.aut π) aux_sym_6690 sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact aux_lem_31598 t aux_lem_22314⟩
end aux_sym_6671.aux_sym_6390.AuxNs4163
