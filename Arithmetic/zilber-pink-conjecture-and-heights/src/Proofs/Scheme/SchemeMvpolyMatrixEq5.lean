import Proofs.MvPolynomial.MvpolyMatrixTrace8
import Proofs.Complex.ComplexSubset2
import Proofs.Matrix.MatrixComplexFilter21

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open aux_sym_9078 Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M : ℕ}

theorem complex_eq_lem_576 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + (n + 1))} (hT : T ∈ aux_sym_10858 g (n + 1)) (t : ℂ) (k : aux_sym_3063 g (n + 1) M) :
    co M (T + aux_sym_119 g n t) k = ex ((aux_sym_317 k.1 0 : ℂ) * (t * aux_sym_317 k.1 0) / 2) * co M T k := by
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_eq_lem_15862 l hT (aux_lem_7241 (n := n) t)
  rw [aux_sym_119, (((aux_sym_8407 g _).1 _ c1).2.2.2 M k).1, (((aux_sym_8407 g _).1 _ hT).2.2.2 M k).1, c2, aux_sym_10146, aux_sym_10046, add_mulVec, dotProduct_add,
    add_div, eq_of_complex_lem_897, ← mul_assoc, mul_comm]
  congr 3
  simp [smul_mulVec, single_mulVec, dotProduct, Function.update_apply]
theorem aux_iff_lem_547 (l : aux_sym_3875) {T T' : aux_sym_3628 (g + (n + 1))} (hT : T ∈ aux_sym_10858 g (n + 1)) :
    T' ∈ aux_sym_179 (aux_decl_215 g (aux_sym_1326 n)) T ↔ ∃ t, T' = T + aux_sym_119 g n t := by
  rw [(((l.fld_1691 g _).2.2 T hT).2.2.2.2.2 _ aux_mem_lem_51).2.2.2]
  exact ⟨fun ⟨S, a, b⟩ => let ⟨t, e⟩ := complex_iff_lem_62.1 a; ⟨t, by rw [b, aux_sym_119, e]⟩, fun ⟨t, e⟩ => ⟨_, complex_iff_lem_62.2 ⟨t, rfl⟩, e⟩⟩
theorem complex_lem_115 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + (n + 1))} (hT : T ∈ aux_sym_10858 g (n + 1)) {f : aux_sym_3628 (g + (n + 1)) → ℂ}
    (hf : f ∈ F.aux_sym_4243 (co M)) : AnalyticOnNhd ℂ (fun t => f (T + aux_sym_119 g n t)) Set.univ := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine fun t _ => complex_analytic_of_mvpoly_lem_9 (fun i => ?_) P
  simp only [complex_eq_lem_576 l aux_sym_8407 hT, ex]
  fun_prop
theorem finrank_eq_lem_50 : Module.finrank ℚ (aux_sym_1326 n) = 1 := finrank_span_singleton fun e => by simpa using congrFun (congrFun e 0) 0

variable (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯)
  {D : AuxNs462 g (n + 1) M (aux_sym_1326 n)} {D₀ : AuxNs462 g (n + 1) M ⊥}
include b hg in
theorem aux_sym_9434 {W : Set (aux_sym_3628 (g + (n + 1)))} : F.aux_sym_223 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 W ↔
    F.aux_sym_223 (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) W ∧ ∀ T ∈ W, aux_sym_179 (aux_decl_215 g (aux_sym_1326 n)) T ⊆ W := by
  have := ((b.aux_sym_10487 g _ M c 𝒯 hg _ D).2.1 ⊤).2.1 W
  rwa [Subfield.coe_top] at this
include G l k b hg in
theorem aux_eq_lem_2194 {W : Set (aux_sym_3628 (g + (n + 1)))} (h : F.auxDef_14139 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 W) :
    F.auxDef_14139 (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) W ∧
      F.dim (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) W = F.dim (aux_sym_10858 g (n + 1)) D.aux_sym_4243 W + 1 := by
  have H : AuxNs165 := ⟨G.f.fld_1768, G.f.fld_1605, l.aux_sym_1008, l.fld_164, l.fld_558, l.aux_sym_8447⟩
  obtain ⟨c1, c2⟩ := (aux_sym_9434 b hg).1 h.1
  have core : ∀ Y, F.aux_sym_223 (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) Y →
      F.aux_sym_223 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 {T ∈ aux_sym_10858 g (n + 1) | ∀ t, T + aux_sym_119 g n t ∈ Y} := fun Y aux_sym_2906 =>
    (aux_sym_9434 b hg).2 ⟨aux_lem_6636 (fun _ h => h.1) fun T hT aux_sym_10039 => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => aux_sym_10039 ⟨hT, h⟩
      obtain ⟨f, x, y, z⟩ := ne_zero_of_complex_lem_74 (mem_of_complex_lem_154 (a := fun T => T + aux_sym_119 g n t) (fun T h => aux_sym_2460 H h t) _ id
        (fun T h => ⟨1, one_ne_zero, by rw [one_smul]; exact funext (complex_eq_lem_576 l b.hB1 h t)⟩) aux_sym_2906) hT fun h => ht h.2
      exact ⟨f, x, fun q hq => y q ⟨hq.1, hq.2 t⟩, z⟩, fun T hT T' h' => by
      obtain ⟨t, rfl⟩ := (aux_iff_lem_547 l hT.1).1 h'
      exact ⟨h'.1, fun u => by rw [eq_of_complex_lem_490 H hT.1]; exact hT.2 _⟩⟩
  have z0 : ∀ T : aux_sym_3628 (g + (n + 1)), T + aux_sym_119 g n 0 = T := fun T => by
    rw [aux_sym_119, zero_smul, show aux_sym_161 g (0 : aux_sym_3628 (n + 1)) = 0 from (linearMapComplexDef_49 g _).map_zero, add_zero]
  have aux_sym_8367 : F.auxDef_14139 (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) W := ⟨c1, h.2.1, fun Y Z aux_sym_2906 aux_sym_6010 s => by
    refine (h.2.2 _ _ (core Y aux_sym_2906) (core Z aux_sym_6010) fun T hT => ?_).imp (fun x T hT => z0 T ▸ (x hT).2 0)
      fun x T hT => z0 T ▸ (x hT).2 0
    have m := aux_sym_840 c1 hT
    by_contra hn
    obtain ⟨t, ht⟩ := not_forall.1 fun h => hn (Or.inl ⟨m, h⟩)
    obtain ⟨u, hu⟩ := not_forall.1 fun h => hn (Or.inr ⟨m, h⟩)
    obtain ⟨f, x1, aux_sym_9368, aux_sym_9616⟩ := ne_zero_of_complex_lem_74 aux_sym_2906 (aux_sym_2460 H m t) ht
    obtain ⟨f', aux_sym_2778, y2, h_step_28263⟩ := ne_zero_of_complex_lem_74 aux_sym_6010 (aux_sym_2460 H m u) hu
    exact ((complex_lem_115 l b.hB1 m x1).eq_zero_or_eq_zero_of_mul_eq_zero (complex_lem_115 l b.hB1 m aux_sym_2778) (fun w _ =>
      mul_eq_zero.2 ((s (c2 T hT ((aux_iff_lem_547 l m).2 ⟨w, rfl⟩))).imp (aux_sym_9368 _) (y2 _))) isPreconnected_univ).elim
      (fun e => aux_sym_9616 (e t trivial)) fun e => h_step_28263 (e u trivial)⟩
  refine ⟨aux_sym_8367, ?_⟩
  obtain ⟨⟨h_step_53088, aux_sym_5355⟩, aux_sym_3724⟩ := b.aux_sym_4840 g (n + 1) M c 𝒯 hg
  obtain ⟨s, hs⟩ := ((G.f.fld_560 _ _ _ D.θ).1 W h.1).1
  obtain ⟨_, _, K, -, aux_sym_5555, aux_sym_3657, -, -, aux_sym_7150⟩ := subfield_complex_mem_of_finset_lem_2 s
  have aux_sym_1123 : F.aux_sym_223 (aux_sym_10858 g (n + 1)) (F.mvpolyComplexCoeffDef_14 D.θ K) W := of_complex_lem_416 (Subfield.closure_le.2 aux_sym_7150) hs
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := (b.aux_sym_10487 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.fld_1557 _ _ _ _ _ aux_sym_5355).1 W K aux_sym_8367 (Set.countable_coe_iff.1 aux_sym_3657)
  have m := aux_sym_840 c1 p1
  have e1 : F.aux_decl_367 (aux_sym_10858 g (n + 1)) (co M) K p = W := (aux_lem_18486 ((aux_sym_1492 W).1 aux_sym_1123).1 p1).antisymm p2
  have e2 : D.aux_decl_367 K p = W := (aux_lem_18486 aux_sym_1123 p1).antisymm fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (aux_sym_1323 hf)⟩
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 (aux_sym_5355.ne p m)
  have aux_sym_7858 := (((G.f.fld_1557 _ _ _ _ _ aux_sym_5355).2 aux_sym_3724 K aux_sym_5555 p m).2 c₀ h₀).2
  have aux_sym_755 := (aux_sym_4257 p m).2.2.1 aux_sym_5555
  have aux_sym_6595 := (aux_sym_4257 p m).2.2.2 ((c2 p p1).trans p2)
  rw [e1] at aux_sym_7858
  rw [e2] at aux_sym_755
  rw [finrank_eq_lem_50] at aux_sym_6595
  rw [aux_sym_755, ← aux_sym_6595]
  exact eq_of_forall_le_iff fun j => (aux_sym_7858 j).trans ((k.hRK _ _ K _ _ (aux_sym_5355.ne p m) (aux_sym_5355.ne p m)).1 c₀ h₀ j).symm
include G l in
theorem aux_lem_31090 {S : Set (aux_sym_3628 (g + (n + 1)))} (h : D₀.aux_sym_1043 S) {x : aux_sym_3628 (g + (n + 1))} (hx : x ∈ aux_sym_10858 g (n + 1))
    (s : aux_sym_179 (aux_decl_215 g (aux_sym_1326 n)) x ⊆ S) : D.aux_sym_1043 S := by
  obtain ⟨𝔥, T, a, -, rfl⟩ := h
  obtain ⟨-, nu, mu, -⟩ := ((l.fld_1691 g _).2.2 x hx).2.2.2.2.2 _ aux_mem_lem_51
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.fld_1393 g _ _ x nu
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, -, aux_sym_2799⟩ := ch.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := l.fld_2917 g _ _ Dc Φ ((fun γ : aux_sym_5458 (g + (n + 1)) => aux_sym_47 γ.1 '' aux_sym_179 𝔥 T) '' (aux_sym_5353 g (n + 1) M : Set _))
    aux_sym_9003 (aux_sym_6212.isConnected ⟨0, aux_sym_2337⟩) ch.aux_sym_5420 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔩, cl⟩ := aux_exists_lem_379 G γ 𝔥
      obtain ⟨aux_sym_7014, -, aux_sym_619, -⟩ := (aux_lem_4573 G l (aux_sym_9218 l hγ) cl).2.2 _ a.1
      exact ⟨𝔩, _, aux_sym_7014 (a.aux_sym_9307 l), aux_sym_619⟩) (by rw [aux_sym_2799]; exact fun _ h => h.1)
    ⟨0, aux_sym_2337, Filter.mem_of_superset (aux_sym_9003.mem_nhds aux_sym_2337) fun w hw => by
      obtain ⟨γ, hγ, T', x1, aux_sym_9368⟩ := s (aux_sym_2799 ▸ Set.mem_image_of_mem Φ hw)
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, aux_sym_9368.symm⟩⟩
  obtain ⟨𝔩, cl⟩ := aux_exists_lem_379 G γ 𝔥
  obtain ⟨-, aux_sym_7014, aux_sym_619, -⟩ := (aux_lem_4573 G l (aux_sym_9218 l hγ) cl).2.2 _ a.1
  simp only [aux_sym_2799, aux_sym_619] at y
  have aux_sym_3354 := (aux_sym_7014 a).aux_lem_26489.1 (y (aux_mem_lem_1481 _ hx))
  rw [← (aux_sym_7014 a).aux_eq_lem_15017 aux_sym_3354] at y
  refine ⟨𝔥, T, a, (aux_lem_4573 G l (aux_lem_7420 l (aux_sym_9218 l hγ)) (aux_lem_2776 γ cl)).2.1 _ fun A hA => ?_, rfl⟩
  obtain ⟨Y, hY, rfl⟩ := ((l.aux_sym_1008 g _).2.2.1 _ A).1 hA
  have e1 := ((l.fld_256 g _ _ x nu).2.2.2.1 𝔩 (aux_sym_3354.aux_sym_9307 l)).2.2.1
  have e2 : aux_sym_5617 (aux_decl_215 g (aux_sym_1326 n) ⊓ 𝔩) x = aux_sym_5617 (aux_decl_215 g (aux_sym_1326 n)) x :=
    Submodule.eq_of_le_of_finrank_le (e1.le.trans inf_le_left) (aux_le_lem_9442 l nu (aux_sym_3354.aux_sym_9307 l) y)
  exact (l.fld_256 g _ 𝔩 x (aux_sym_3354.aux_sym_9307 l)).2.2.2.2 Y ((e2.ge.trans e1.le) (aux_mem_lem_928 hY x)).2
include G l k b hg in
theorem eq_of_scheme_lem_344 (sp : D.Spec) (aux_sym_4919 : F.auxDef_10868 (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) D₀.aux_sym_1043) {V W : Set (aux_sym_3628 (g + (n + 1)))}
    (aux_sym_3048 : F.aux_sym_223 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 V) (o : F.auxDef_1201 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 D.aux_sym_1043 V W) :
    F.auxDef_1201 (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) D₀.aux_sym_1043 V W ∧ {S | D₀.aux_sym_1043 S ∧ W ⊆ S} = {S | D.aux_sym_1043 S ∧ W ⊆ S} := by
  obtain ⟨x, hx⟩ := o.1.2.1
  have eq : ∀ W', W ⊆ W' → {S | D₀.aux_sym_1043 S ∧ W' ⊆ S} = {S | D.aux_sym_1043 S ∧ W' ⊆ S} := fun W' s => Set.ext fun S =>
    and_congr_left fun h => ⟨fun a => aux_lem_31090 G l a (aux_sym_840 o.1.1 hx) ((((aux_sym_9434 b hg).1 o.1.1).2 x hx).trans (s.trans h)),
      fun ⟨𝔥, T, a, u, e⟩ => ⟨𝔥, T, a, (aux_lem_2618 bot_le).trans u, e⟩⟩
  obtain ⟨⟨h_step_53088, aux_sym_5355⟩, aux_sym_3724⟩ := b.aux_sym_4840 g (n + 1) M c 𝒯 hg
  have no := (G.f.fld_1818 _ _ _ _ _ aux_sym_5355).1
  obtain ⟨s1, s2⟩ := aux_eq_lem_2194 G l k b hg o.1
  refine ⟨⟨s1, o.2.1, fun W' aux_sym_3055 aux_sym_2416 aux_sym_9490 => ?_⟩, eq W subset_rfl⟩
  obtain ⟨s, hs⟩ := ((G.f.fld_560 _ _ _ D.θ).1 V aux_sym_3048).1
  obtain ⟨_, _, K, -, aux_sym_5555, aux_sym_3657, -, -, aux_sym_7150⟩ := subfield_complex_mem_of_finset_lem_2 s
  obtain ⟨aux_sym_1323, aux_sym_1492, -⟩ := (b.aux_sym_10487 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.fld_1557 _ _ _ _ _ aux_sym_5355).1 W' K aux_sym_3055 (Set.countable_coe_iff.1 aux_sym_3657)
  have aux_sym_2778 : W' ⊆ D.aux_decl_367 K p := fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (aux_sym_1323 hf)⟩
  have y2 := ((G.f.fld_1557 _ _ _ D.θ D.𝒯 D.model).2 (b.aux_sym_10487 g _ M c 𝒯 hg _ D).1 K aux_sym_5555 p (aux_sym_840 aux_sym_3055.1 p1)).1
  have h_step_28263 := o.2.2 _ y2 (aux_sym_2416.trans_subset aux_sym_2778) (aux_lem_18486 (of_complex_lem_416 (Subfield.closure_le.2 aux_sym_7150) hs) (aux_sym_9490 p1))
  obtain ⟨S, hS⟩ := aux_sym_4919.2 W s1
  obtain ⟨S', hS'⟩ := aux_sym_4919.2 W' aux_sym_3055
  have a := hS
  have a' := hS'
  rw [eq W subset_rfl] at a
  rw [eq W' aux_sym_2416.subset] at a'
  have a'' : IsLeast {S | D.aux_sym_1043 S ∧ F.aux_decl_367 (aux_sym_10858 g (n + 1)) D.θ K p ⊆ S} S' :=
    ⟨⟨a'.1.1, aux_lem_18486 (of_complex_lem_416 (le_of_complex_lem_46 K) (AuxNs462.of_scheme_lem_475 G sp a'.1.1)) (a'.1.2 p1)⟩,
      fun _ h => a'.2 ⟨h.1, aux_sym_2778.trans h.2⟩⟩
  have aux_sym_8367 := fun S h => (sp.sub S h).1
  have d1 := (aux_eq_lem_2194 G l k b hg (aux_sym_8367 S a.1.1)).2
  have d2 := (aux_eq_lem_2194 G l k b hg (aux_sym_8367 S' a'.1.1)).2
  have d3 := (aux_eq_lem_2194 G l k b hg y2).2
  have aux_sym_5663 := (G.f.fld_1254 _ _ _ no).2.2.2.1 W' (F.aux_decl_367 (aux_sym_10858 g (n + 1)) D.θ K p) aux_sym_2778
  unfold F.aux_sym_3781 at h_step_28263 ⊢
  rw [aux_sym_2832.K.ComplexNs2.aux_eq_lem_13040 (D.aux_sym_3806 G).bdd aux_sym_8367 a, aux_sym_2832.K.ComplexNs2.aux_eq_lem_13040 (D.aux_sym_3806 G).bdd aux_sym_8367 a''] at h_step_28263
  rw [aux_sym_2832.K.ComplexNs2.aux_eq_lem_13040 no.bdd aux_sym_4919.1 hS, aux_sym_2832.K.ComplexNs2.aux_eq_lem_13040 no.bdd aux_sym_4919.1 hS']
  omega
end aux_sym_2832.aux_sym_220
