import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem5
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Polynomial.PolyComplex
import Proofs.IntermediateField.IntermediateFieldPolyMatrix31
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly104
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 aux_sym_10647 aux_sym_3308)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [hp : Fact p.Prime] {e : aux_sym_6649 D C p}
variable {Y c₀ Λ} {P : aux_sym_3628 e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : aux_sym_5898 D.n} {r₀ c c' : ℕ}
omit hp in
theorem ring_hom_complex_eq_lem_14 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 ζ).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 ζ')) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (z : ℂ) => IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  aux_sym_4729.AuxNs5718.aux_sym_68 9 (ring_hom_complex_eq_lem_4 h h') fun R b s => (aux_sym_4729.AuxNs5718.AuxStruct4.aux_lem_31725 R _ _ b s.1 s.2).imp fun _ k => ⟨k.1, aux_sym_4729.AuxNs5718.AuxNs6154.aux_lem_1861 k.1, k.2⟩
omit hp in
theorem aux_lem_23900 : auxDef_11687 := by
  rintro S ⟨env, rec, root, aux_sym_886, grp, -, aux_sym_9570, base, rat, aux_sym_8436, aux_sym_2337, tor, pass, aux_sym_6591, theta, aux_sym_499, den, ord, -, -⟩ hb aux_sym_5619 D aux_sym_10991 r₀ hr h2
  obtain ⟨g, c1, ζ, aux_sym_7014, env⟩ := env D aux_sym_10991
  obtain ⟨aux_sym_2847, ζ', hR, aux_sym_619, rec⟩ := rec D aux_sym_10991
  obtain ⟨aux_sym_10075, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, aux_sym_2634, aux_sym_6603⟩ := ring_hom_complex_eq_lem_14 aux_sym_7014 aux_sym_619
  obtain ⟨aux_sym_2906, hY, aux_sym_886⟩ := aux_sym_886 D _ g aux_sym_10991
  obtain ⟨c2, -, grp⟩ := grp D _ g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_9570⟩ := aux_sym_9570 D _ g aux_sym_10991
  obtain ⟨aux_sym_10046, -, base⟩ := base D _ g aux_sym_10991
  obtain ⟨aux_sym_4544, -, rat⟩ := rat D _ g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_8436⟩ := aux_sym_8436 D _ g aux_sym_10991
  obtain ⟨aux_sym_6317, -, aux_sym_2337⟩ := aux_sym_2337 D _ g aux_sym_10991
  obtain ⟨aux_sym_4986, -, tor⟩ := tor g.toAuxStruct242
  obtain ⟨aux_sym_6792, hP, pass⟩ := pass D _ g aux_sym_10991
  obtain ⟨aux_sym_9575, -, aux_sym_6591⟩ := aux_sym_6591 D _ g aux_sym_10991
  obtain ⟨h_step_42461, -, ord⟩ := ord D _ g aux_sym_10991
  obtain ⟨aux_sym_7589, -, hb⟩ := hb D _ g aux_sym_10991
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨aux_sym_10316, den⟩ := den D
  have h0 : 0 < aux_sym_10075 * (aux_sym_6792 * aux_sym_2847) := by positivity
  obtain ⟨aux_sym_6769, -, aux_sym_5619⟩ := aux_sym_5619 r₀ _ hr.out.pos h0 D _ g aux_sym_10991
  refine ⟨_, c1 + aux_sym_2847 + aux_sym_2906 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_6792 + aux_sym_9575 + h_step_42461 + aux_sym_7589 + aux_sym_6769 + r₀, z, h0, aux_sym_2634,
    fun p v y u cp aux_sym_10448 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (aux_sym_6603 _ hz).1
  have G : aux_sym_5294 e := fun a h => ⟨((aux_sym_9570 p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : aux_sym_491 e (3 * r₀) aux_sym_2847 aux_sym_10075 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (aux_sym_6603 _ hz).2, root p⟩
  obtain ⟨Y, aux_sym_886⟩ := aux_sym_886 p e eg (by omega)
  obtain ⟨E, b, γ, aux_sym_6587, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_step_17050, h_step_25330, h_step_31012, aux_sym_2271⟩ := (aux_sym_2337 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk aux_sym_6587 aux_sym_10448 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_step_17050 h_step_25330
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_step_31012
  have wn := bs.2.2.2.2.2
  have aux_sym_9323 := aux_sym_8436 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, aux_sym_9222⟩ := tor p e.toLoc (congrArg AuxStruct292.toAuxStruct242 eg) (by omega) b {j ^ m} (aux_mem_lem_1077 wn).1 aux_sym_9323.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem aux_sym_7167 m, aux_sym_9323.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) aux_sym_4350), Commute.pow_left aux_sym_725 m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := aux_decl_977 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, aux_sym_6886⟩ := pass p e eg (by omega) _ Y aux_sym_886 ⊤ _ b γ ϱ B bs (aux_mem_lem_1077 wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := aux_sym_6886.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := aux_sym_6591 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (aux_sym_6886.fix _ _ pp (aux_sym_9222 _ (Finset.mem_singleton_self _))) (aux_sym_2271.pow hm)
  have ta := ta γ (aux_mem_lem_2506 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (aux_sym_6792 * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP aux_sym_886 (aux_lem_30252 bs).1
    (aux_lem_30252 bs).2 bs wn aux_sym_6886 ha
  obtain ⟨α, β, -, -, -, -, -, -, aux_sym_6595, aux_sym_8537, mt', h_step_11456, δ, d1, d2, d3, aux_sym_5663⟩ := aux_sym_6886.aux_sym_7902 R G (by omega) hR bs.2.2.2.1 mt ta mv (aux_sym_6792 * aux_sym_2847)
  obtain ⟨t, ht, sp⟩ := (aux_sym_499 D _ x mt').2
  obtain ⟨θ, N, -, h_step_28617, -, h_step_41897⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (aux_lem_21089 mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_step_18029 := h_step_41897 1 one_pos
  rw [pow_one] at h_step_18029
  have i0 : AuxNs742 D _ θ := ⟨h_step_28617.2.1, (aux_lem_25016 h_step_28617).2.1, fun z hz => (h_step_18029.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have h_step_34343 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (aux_sym_2988 h_step_18029.1) 1) _)
  have aux_sym_9054 := fun δ N' i => den _ x θ δ N N' mt' i0 i (aux_lem_25016 h_step_28617) h_step_34343
  have aux_sym_3262 := of_poly_finrank_lem (E := (aux_sym_2906 * aux_sym_6792 * (a + 1) * p ^ (aux_sym_6792 * (B + 1) + 1)) ^ h_step_42461 + N + (N + 2) ^ aux_sym_10316 * p ^ (aux_sym_10075 * (aux_sym_6792 * aux_sym_2847)) +
      ((N + 2) ^ aux_sym_10316 + (aux_sym_10075 * (aux_sym_6792 * aux_sym_2847) + 1) * (f * aux_sym_2847)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ aux_sym_6587 lw (G.aux_decl_130 (aux_mem_lem_2506 bs.2.2.2.1)).1
    (fun q => (aux_lem_12701 bs.2.2.2.1 q).2) aux_sym_6595 aux_sym_8537 mt' ((h_step_11456 γ).1 ta) i0 (aux_lem_25016 h_step_28617) (aux_sym_9054 θ 1 i0).2.1 ⟨(aux_sym_9054 θ 1 i0).1, h_step_34343⟩
    (fun δ N' i => (aux_sym_9054 δ N' i).2.2) d1 d2 (Nat.mul_pos aux_sym_6886.frob.1 hR) d3 aux_sym_5663
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ aux_sym_6769 ≤ p ^ (c1 + aux_sym_2847 + aux_sym_2906 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_6792 + aux_sym_9575 + h_step_42461 + aux_sym_7589 + aux_sym_6769 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_5619 p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk aux_sym_6587 aux_sym_3262
  refine ⟨_, _, x, w, _, θ, δ, aux_sym_3262, ?_, fun aux_sym_8275 => ?_, trivial⟩
  · rw [mul_comm aux_sym_10075]
    exact ((mul_dvd_mul_right aux_sym_6886.frob.2.2.1 aux_sym_2847).trans (aux_lem_16213 hR)).trans ((dvd_mul_right _ _).trans (aux_lem_16213 hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := aux_sym_5336 aux_sym_8275
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩
end aux_sym_6671.aux_sym_4504
