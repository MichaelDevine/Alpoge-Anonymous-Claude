import Proofs.Derivation.DerivationMatrixDet50
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrimeComplex5
import Proofs.Matrix.MatrixFinsetCard16
import Proofs.Matrix.MatrixRingHomPrime3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 K A MvPowerSeries
open AuxNs6498 (AuxStruct121)
section
variable {n l p : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : aux_sym_5046 n A}
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q : aux_sym_3628 e} {η : aux_sym_5046 D.n (aux_sym_1633 p)} {Λ : aux_sym_5566.AuxStruct24 e.l}
  {c c' : AuxStruct121 e.w C e.s 3} {h h' b b' g : aux_sym_5046 e.s.N e.K} {k k' : aux_sym_5046 e.s.N ℂ} {G G' j : aux_sym_5046 e.s.N e.W} {Y : aux_sym_5046 e.s.N e.w.V}
variable (E : aux_sym_2532 e)
include E
omit E
variable (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_7314 : auxDef_6781) (red : auxDef_6625)
include ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red
theorem aux_lem_1869 : auxDef_715 := fun D C g s => (aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s).aux_lem_508 fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := aux_exists_lem_96 n
    refine ⟨aux_lem_1942 (aux_lem_6399 E.aux_lem_226 n.1) ((E.aux_eq_lem_14137 (aux_decl_7 u.1) t).2.symm ▸ v) u (t.symm E.v K (aux_decl_7 u.1)), fun S w => w.elim (E.trans n) (aux_lem_1231 n),
      fun η i => ?_, fun g => aux_lem_1942 (aux_lem_13289 n.1 g).2 (by rw [mul_assoc]; exact aux_lem_12270 u g) (aux_lem_12270 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.aux_sym_192 n w
      exact aux_lem_1942 (E.aux_sym_2058 P Q n.1 η (aux_mem_lem_378 i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.aux_sym_5343 n a'
    obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := (E.hk P c _ _ a 1 aux_mem_lem_2575).2 _ _ _ ((aux_sym_6640 P).symm ▸ w)
    have r : h⁻¹ * h' * (aux_sym_3836 e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← aux_sym_725, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := of_det_lem_7 aux_sym_4350 (det_lem_27 (E.aux_decl_416 (e.K.subtype.comp e.W.subtype) (aux_sym_2467 aux_sym_7167)).1).isRegular
      (inv_eq_right_inv r ▸ aux_lem_100 f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.aux_sym_2534 E.v K (aux_decl_7 w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact aux_lem_6074 E.aux_lem_226 w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.aux_sym_4542 m
  have u := m.2.1
  have o := aux_decl_7 u.1
  have d := fun {g} (m : g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring e.K)) => det_lem_27 (E.aux_decl_416 e.W.subtype m).1
  refine ⟨aux_lem_1942 ?_ (by rwa [map_one, mul_one]) u (.aux_sym_169 E.v K o _), (E.aux_sym_3054 m).elim fun j w => ⟨_, E.aux_sym_10449.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => aux_sym_3725.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact aux_lem_12270 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := aux_mem_lem_1410 u
    exact aux_lem_19898 (aux_lem_21268 w) (aux_lem_21268 w) k (aux_sym_7579.aux_sym_169 (aux_lem_8419 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, aux_sym_7167, w⟩ := E.aux_eq_lem_11867 m i w
    exact ⟨_, w.mk, _, E.aux_sym_10449.2 ⟨j, aux_sym_7167, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = aux_decl_436 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.aux_decl_416 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.aux_sym_4542 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, aux_sym_7167, F, Y, aux_sym_2778, w, t, q⟩ := E.aux_sym_1126 m m' n.1
      obtain rfl : h = h' * aux_sym_4323 e j * aux_sym_4323 e Y := aux_lem_11776 ((E.aux_sym_5103 n u w.2.1 t).trans (map_mul (aux_sym_3549 e) _ (aux_sym_4323 e Y)).symm)
      have s := aux_sym_7737 w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.aux_decl_416 (.id _) (mul_mem aux_sym_7167 aux_sym_2778)
      exact ⟨(E.aux_decl_336 m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.aux_sym_10449.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_lem_27 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, aux_sym_7167, F, Y, aux_sym_2778, w, t, -⟩ := E.aux_sym_1126 m m' r
    have i := mul_mem w.1 ((E.aux_decl_416 (.id _) aux_sym_2778).2.2 e.W.subtype)
    have s : ∀ g, aux_sym_3549 e g * aux_sym_3549 e (h' * aux_sym_4323 e j) * aux_sym_3836 e (Y.map e.ι) = aux_sym_3549 e (g * (h' * aux_sym_4323 e j * aux_sym_4323 e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (aux_sym_4323 e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.aux_decl_416 e.W.subtype i).2.1, aux_lem_1942 (aux_lem_13289 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (aux_lem_12270 w.2.1 _) t⟩, fun g n => by
        rw [aux_lem_11776 ((E.aux_sym_5103 n.2 u (aux_lem_12270 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.aux_sym_7426 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 t.aux_sym_117) (aux_sym_3549 e h * aux_sym_3836 e Y⁻¹)
  refine ⟨Q, c, x', _, aux_lem_1942 r ((E.aux_eq_lem_14137 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = aux_sym_3549 e h * aux_sym_3836 e Y⁻¹ * aux_sym_3836 e Y from (E.aux_eq_lem_14137 o t).1.symm, mul_assoc _ (aux_sym_3836 e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.aux_decl_416 e.W.subtype m.1).1.1.1.map (aux_sym_3549 e)).mul ((aux_lem_28887 (t.aux_decl_416 E.v K o).1).1.1.map (aux_sym_3836 e))))]⟩
theorem aux_lem_6916 (aux_sym_6733 : ringHomDef_185) (aux_sym_445 : idealRingHomDef_8) : auxDef_9384 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c2, -, h2⟩ := aux_sym_6733 _ _ g.H g.hH.1
  obtain ⟨aux_sym_10146, -, h3⟩ := aux_sym_445 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + aux_sym_10146, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, aux_sym_5270, rfl⟩ i ⟨j, aux_sym_3336, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, aux_sym_9946, aux_sym_3185⟩ := E.aux_sym_4542 m
  obtain ⟨k, aux_sym_5336, rfl⟩ := E.aux_sym_10449.1 aux_sym_5270
  obtain ⟨j, aux_sym_7167, rfl⟩ := E.aux_sym_10449.1 aux_sym_3336
  have w := aux_sym_7314.2 p e.toLoc
  have aux_sym_1197 := (E.aux_decl_416 (.id _) aux_sym_5336).1
  have aux_sym_10368 := (E.aux_decl_416 (.id _) aux_sym_7167).1
  obtain ⟨n, a, o, aux_sym_9569, aux_sym_2072, aux_sym_6713⟩ := h2 Λ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ e.ringHomDef_149 _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, aux_lem_28887 aux_sym_10368, rfl⟩
  have cm : AuxNs4985 e.ringHomDef_149 (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.aux_decl_336 m1 aux_sym_3185).1.mul_left_cancel (show _ * aux_sym_4323 e _ = _ * aux_sym_4323 e _ by
      rw [aux_sym_6713, map_mul, ← mul_assoc, aux_sym_3185, map_mul, show aux_sym_4323 e (k.map e.ringHomDef_149) = aux_decl_436 e (aux_sym_4323 e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (det_lem_27 (E.aux_decl_416 e.W.subtype i).1), mul_assoc (h * aux_sym_4323 e k),
        show (h * aux_sym_4323 e k)⁻¹ * b * aux_decl_436 e (h * aux_sym_4323 e k) = _ from q, map_mul, show aux_sym_4323 e (aux_sym_2935 p e.H e.μ e.W) = _ from eq_of_ring_hom_lem_222 _,
        mul_assoc (h * aux_sym_4323 e k), mul_assoc (aux_sym_4323 e j), ← mul_assoc (e.H.aux_sym_9569 _ _), (aux_eq_lem_15608 (aux_sym_6537 e.toAuxStruct242) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (det_lem_27 aux_sym_10368), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, aux_sym_2616, aux_sym_9157⟩, Y, y, aux_sym_3991⟩, -⟩ := h3 ⊤ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ _ _ (aux_decl_7 u.1) _ n e.ringHomDef_149 a.φ x G a.G k⁻¹ aux_sym_9569
    (E.aux_sym_4537 ▸ inferInstance) aux_sym_9946 (o.wn.imp fun _ t => ⟨aux_lem_33302 t.1, t.2⟩) (aux_lem_28887 aux_sym_1197) (aux_lem_28022 cm (det_lem_27 aux_sym_1197))
  obtain ⟨Q, r, v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 (E.t y).aux_sym_117) (aux_sym_3549 e (h * aux_sym_4323 e k) * aux_sym_3549 e (aux_sym_4323 e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(aux_sym_2072 i).1, aux_sym_9569.2.2.1 i⟩, aux_sym_9569.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, aux_sym_4565 u.1, aux_sym_2616, aux_sym_9157⟩, _, i, Q, aux_lem_1942 r (by
    rwa [show aux_sym_3836 e (Y.map e.ι) = aux_sym_3549 e (aux_sym_4323 e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from aux_sym_3991, mul_assoc, ← map_mul, mul_nonsing_inv _ (det_lem_27 aux_sym_1197), map_one, mul_one]) v (E.t y), v⟩, rfl⟩
theorem aux_lem_10929 (aux_sym_1652 : ringHomDef_161) : auxDef_10141 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c2, -, h2⟩ := aux_sym_1652 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, aux_sym_2072, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, aux_sym_2616, aux_sym_9157⟩, h, i, P, aux_sym_10648, u⟩ Z ρ z aux_sym_3459 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := aux_sym_7314.2 p e.toLoc
  have aux_sym_1197 : auxDef_3608 e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, aux_sym_9551, aux_sym_5355, t, fl⟩ := T.aux_sym_7426 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (aux_sym_3459 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.aux_decl_44 E.v (E.K ⊤) (aux_decl_7 u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (aux_decl_7 u.1) fun i =>
    h2 Λ p _ aux_decl_168 (by omega) (aux_sym_6537 e.toAuxStruct242) _ _ a o _ _ _ _ ⊤ n e.ringHomDef_149 a.φ (.id _) F a.G G _ (aux_lem_7800 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (aux_sym_2072 i).2, pc⟩ ⟨1, K.aux_sym_62 o (ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 o.pad.1) a.φ, (one_mul _).symm⟩ aux_sym_2616
      (aux_lem_28022 aux_sym_9157 (det_lem_27 aux_sym_1197)) _ (aux_sym_7769 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 t'.aux_sym_117) (aux_sym_3549 e h * aux_sym_3836 e Y⁻¹ * aux_sym_3836 e (κ.map ev))
  have n' : aux_sym_7106 Q U := E.trans aux_sym_10648 (aux_lem_1942 r (by
    rw [aux_lem_25977 (det_lem_27 aux_sym_1197), aux_lem_25977 (det_lem_27 aux_sym_1197)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (det_lem_27 (of_ring_hom_lem_48 aux_sym_1197 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 aux_sym_1197 ev)), map_mul, ← mul_assoc, (E.aux_eq_lem_14137 o t).1]) v t')
  obtain ⟨y, b, F', s, aux_sym_1352, -⟩ := aux_mem_lem_1410 v
  obtain ⟨_, aux_sym_3525, aux_sym_1959⟩ := E.G
  have ay := t.aux_decl_416 E.v K o
  have gi := mul_mem ((E.aux_decl_416 e.W.subtype i).2.2 e.K.subtype) ((E.aux_decl_416 e.ι (E.aux_decl_416 e.ι (aux_sym_3525.aux_sym_3679 (map_natCast e.ι _ ▸ aux_sym_1959.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have aux_sym_6346 : AuxNs462 I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (aux_sym_5355 f)
  refine ⟨_, ev, _, aux_sym_1352, aux_lem_1231 n' s, ⟨(aux_lem_1231 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (aux_decl_233 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, aux_sym_4737 v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.aux_sym_4369 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => aux_lem_8257 _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using aux_sym_6346 (.C (constantCoeff f)), fun j => by
        simp [(aux_sym_2072 j).1]⟩ ⟨aux_lem_8257 _, fun _ => rfl⟩) (.C x)
  · refine (aux_iff_lem_35.1 (by simpa using Ideal.mem_span_singleton.1 (aux_sym_5355 (X j)))).trans (aux_sym_9551.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ aux_sym_3459 i)
    rw [u, aux_lem_102]
    exact r1
  rwa [show e.C h = aux_sym_3549 e h * aux_sym_3836 e Y⁻¹ * aux_sym_3836 e Y from (E.aux_eq_lem_14137 o t).1.symm, mul_assoc _ (aux_sym_3836 e Y),
    nonsing_inv_mul_cancel_left _ _ (det_lem_27 (E.aux_decl_416 (e.K.subtype.comp e.W.subtype) gi).1)]
end aux_sym_6671.aux_sym_4504.aux_sym_10933
