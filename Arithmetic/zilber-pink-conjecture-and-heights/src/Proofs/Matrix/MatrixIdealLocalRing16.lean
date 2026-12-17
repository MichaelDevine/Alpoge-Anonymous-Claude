import Proofs.Matrix.MatrixDetIdeal8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3383
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 IsLocalRing
open Ideal (mem_span_singleton)
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {k : ℕ} {J J' : aux_sym_8064 e k} {z : J.U.S →+* e.W}
  {z' : J'.U.S →+* e.W} {α β : aux_sym_5046 D.n ℚ} {E E₀ : AuxStruct153 e} {g g' s ε : aux_sym_4702 e} {𝔥 : aux_sym_10496}
def AuxNs21 (J : aux_sym_8064 e k) (z : J.U.S →+* e.W) (ε : aux_sym_4702 e) : Prop := AuxNs120 e.H.L ε ∧ AuxNs6441 e.H e.μ ε ∧ ∃ G,
  aux_sym_7528 p e.H (e.aux_sym_78 J.a J.φ) e.ringHomDef_149 (z.comp J.I.x) G ∧ AuxNs4985 e.ringHomDef_149 G (aux_sym_2935 p e.H e.μ e.W) ε ∧ AuxNs4985 e.ringHomDef_149 G (J.I.c.G.map z) (J.I.e.map z)
theorem aux_lem_13321 {T} (h : AuxNs6498.AuxNs5559 D e.r 3 T α) : AuxStruct26 D p α := let ⟨j, h⟩ := h.1
  ⟨_, (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.aux_sym_7617.2.2.1)).symm).pow_left j, h⟩

namespace AuxStruct224
variable (κ : AuxStruct224 e 𝔥)
include κ
theorem aux_sym_6437 (J : aux_sym_8064 e k) : ∃ (V : aux_sym_1547 e) (I : aux_sym_10610 J.a V J.φ k), ∃ π, aux_decl_886 I π J.I.x ∧ aux_sym_2733 J.a V I.x := by
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨G, b, c⟩ := J.I.fr.2.2.2
  obtain ⟨V, I, π, t⟩ := ((n _ J.aux_sym_3979 _ J.ha).2.2 _ _ J.nb).2.2 J.φ k J.aux_sym_4565 (aux_lem_9209 κ.aux_decl_88.1 J.U.pad κ.aux_decl_287 (κ.aux_decl_7 J) b
    (aux_lem_23276 (aux_sym_8164 e.toAuxStruct242) J.U.pad.1 ((κ.ex J.U.pad J.I.ok.1.pad.2 (κ.aux_decl_7 J) _).2 G b)
      (aux_lem_16016 J.I.fr.1.1.1 J.I.fr.2.1 (aux_lem_11199 J.I.ok.2.2) c)))
  exact ⟨V, I, π, t, fun i => (I.aux_sym_6249 i).1, fun v j => by
    rw [t.hm.2.1]; exact J.nb.2 (v.comp π) ((t.hm.1.aux_sym_4775 v).trans j)⟩
variable (r : aux_sym_9152 e E₀)
include r
theorem aux_sym_638 (b : AuxStruct26 D p β) (on : J.aux_sym_7508 z (aux_sym_79 β D.y₀) E) : ∃ ε, aux_sym_4323 e ε * E * aux_decl_38 β = E₀ ∧ AuxNs21 J z ε := by
  obtain ⟨x, ε, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := r.2 _ J.aux_sym_3979 _ J.ha β _ E b on
  obtain rfl : z.comp J.I.x = x := RingHom.ext fun f => aux_injective_lem_273 e.toLoc (DFunLike.congr_fun e1 f)
  obtain ⟨G, f⟩ := (κ.ex κ.aux_decl_88.2.1 κ.aux_sym_4565 (κ.aux_decl_7 J) (z.comp J.I.x)).1
  have c := aux_sym_6595 G ⟨_, J.aux_sym_4565, f⟩
  exact ⟨ε, aux_sym_755, e2, aux_sym_7858, G, f, c, κ.aux_sym_1126 κ.aux_decl_88.2.1 κ.aux_sym_4565 f e2.1 aux_sym_7858 aux_lem_21191 c⟩
theorem aux_sym_105 (b : AuxStruct26 D p β) (on : J.aux_sym_7508 z (aux_sym_79 β D.y₀) E) (u : aux_sym_4323 e ε * E * aux_decl_38 β = E₀) : AuxNs21 J z ε := by
  obtain ⟨ε', v, t⟩ := κ.aux_sym_638 r b on
  obtain ⟨d, -, b⟩ := b
  have := congrArg (fun x : AuxStruct153 e => x * aux_decl_38 β⁻¹) (v.trans u.symm)
  simp only [Matrix.mul_assoc, aux_eq_lem_4216 b, Matrix.mul_one] at this
  exact aux_lem_22595 (eq_of_complex_lem_511 on this) ▸ t
theorem aux_sym_7983 (o : z ∈ ringHomDef_110 J.I E₀ g) (o' : z' ∈ ringHomDef_110 J'.I E₀ g') : aux_sym_5268 J.U (ringHomDef_110 J.I E₀ (g * s)) z → aux_sym_5268 J'.U (ringHomDef_110 J'.I E₀ (g' * s)) z' := by
  obtain ⟨s1, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨s2, β', E', ε', b', aux_sym_10396, u', c'⟩ := o'
  have i := aux_sym_1904 (κ.aux_sym_105 r b on u).1.1
  have i' := aux_sym_1904 (κ.aux_sym_105 r b' aux_sym_10396 u').1.1
  obtain ⟨d, -, hb⟩ := id b
  refine κ.trans (c := ε'⁻¹ * ε) (h := g' * ε * (J.I.e.map z)⁻¹) (E' := E') s1 s2 (aux_lem_27235 b' (aux_lem_4445 b)) on (by
    rwa [← aux_lem_12298, mul_assoc, aux_eq_lem_14076 hb, mul_one]) ?_ (aux_lem_28918 (aux_sym_7422 _ c') (aux_lem_21491 ?_))
    (aux_lem_28918 (aux_lem_21491 ?_) (aux_lem_28918 (aux_lem_30639 (g' * ε * (J.I.e.map z)⁻¹) (aux_sym_7422 (ε⁻¹ * s) (aux_lem_28225 c))) (aux_lem_21491 ?_)))
  · rw [← Matrix.one_mul E', ← aux_eq_lem_4373, ← nonsing_inv_mul _ i', aux_sym_561, aux_sym_561, aux_eq_lem_12289, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * E'), u', ← u]
    simp only [Matrix.mul_assoc, aux_eq_lem_4216 hb, Matrix.mul_one]
  · rw [mul_assoc g', mul_nonsing_inv_cancel_left _ _ i', nonsing_inv_mul_cancel_right _ _ (J.aux_decl_215 z)]
  · rw [mul_assoc g, mul_nonsing_inv_cancel_left _ _ i]
  rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (J.aux_decl_215 z), mul_assoc, mul_nonsing_inv_cancel_left _ _ i]
theorem aux_sym_1032 (J : aux_sym_8064 e k) : J.U.aux_sym_10647 {z | ∃ α E, AuxNs6498.AuxNs5559 D e.r 3 ⊤ α ∧ J.aux_sym_7508 z (aux_sym_79 α D.y₀) E} := fun f v =>
  (𝔥.aux_sym_4847 p _ _ J.U κ.aux_decl_88).2.2.2.1 f fun z s _ => by_contra fun a => by
    obtain ⟨_, n⟩ := κ.nb
    obtain ⟨-, -, P, -, -, -, sj, -⟩ := 𝔥.aux_sym_7314.2 p e.toLoc
    obtain ⟨y, E, on⟩ := J.nb.2 (e.ι.comp z) (congrArg e.ι.comp s)
    obtain ⟨α, E', w, al, j, aux_sym_10396, u⟩ := ((n _ J.aux_sym_3979 _ J.ha).2.2 _ _ J.nb).2.1 ⊤ (.inl rfl) z s y ⟨aux_mem_lem_249 (aux_lem_8419 on), L.aux_lem_29828⟩ E f on
      (aux_lem_4324 κ.aux_decl_88.2.1 κ.aux_decl_88.2.2.1 a)
    obtain ⟨x, -, h, -⟩ := r.2 _ J.aux_sym_3979 _ J.ha α _ E' (aux_lem_13321 al) aux_sym_10396
    obtain ⟨z₁, s₁, rfl⟩ := eq_of_ring_hom_lem_148 𝔥.el 𝔥.eps P κ.aux_decl_88 𝔥.aux_sym_4847 (fun x => (sj x).imp fun a h u => by
      obtain ⟨t, q⟩ := IsUnit.exists_right_inv u
      refine (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.aux_sym_3482 _).1 t.2)).ne ?_
      rw [← map_mul, ← map_one e.v.ν]
      exact congrArg (fun t : e.w.V => e.v.ν t.1) q) j fun i => (congrArg w (J.nb.1 i)).symm.trans (DFunLike.congr_fun h _)
    exact pm P (mem_span_singleton.2 (of_ring_hom_lem_150 e.ι (v z₁ s₁ ⟨α, E', al, aux_sym_10396⟩))) u
theorem self (o : z ∈ ringHomDef_110 J.I E₀ g) : aux_sym_5268 J.U (ringHomDef_110 J.I E₀ g) z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ κ.aux_decl_88.1.ne_zero⟩
  obtain ⟨x, L⟩ := fin κ.aux_decl_88 𝔥.aux_sym_4847 (𝒪 := fun x : aux_sym_5046 _ (ZMod (p ^ k)) => ringHomDef_110 J.I E₀ (aux_sym_7081 _ x)) ((κ.aux_sym_1032 r J).mono fun z s ⟨α, E, al, on⟩ =>
    let ⟨ε, u, a, f, _, b, c, _⟩ := κ.aux_sym_638 r (aux_lem_13321 al) on
    (κ.aux_sym_5923 κ.aux_decl_88.2.1 κ.aux_sym_4565 b a.1 f aux_lem_21191 c κ.aux_decl_88.2.2.1.isPrime).imp fun _ h => ⟨s, α, E, ε, aux_lem_13321 al, on, u, h⟩) z
  obtain ⟨y, -, o', L'⟩ := (L.aux_decl_224 κ.aux_decl_88).aux_decl_243 L
  simpa only [mul_one] using κ.aux_sym_7983 r (s := 1) o' o (by rwa [mul_one])
theorem aux_decl_142 (c : aux_sym_995 J.U (ringHomDef_110 J.I E₀ g) z) : aux_sym_5268 J.U (ringHomDef_110 J.I E₀ g) z := c.aux_decl_142 κ.aux_decl_88 𝔥.aux_sym_4847 fun _ _ => κ.self r
theorem aux_sym_8248 (m : g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149) (o : z ∈ ringHomDef_110 J.I E₀ g') : ∃ (J₁ : aux_sym_8064 e k) (y : _), y ∈ ringHomDef_110 J₁.I E₀ (g * g') := by
  obtain ⟨s, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨-, -, G, f, -, d⟩ := κ.aux_sym_105 r b on u
  obtain ⟨V, I, π, t, n⟩ := κ.aux_sym_6437 J
  have a := aux_lem_8359 κ.aux_sym_1573 m
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := t.un _ _ z G _ _ κ.aux_decl_88.2.1 κ.aux_sym_4565 f (aux_lem_2273 (aux_lem_8753 κ.aux_sym_1573 m) (aux_lem_10691 J.I.fr.1 z)) (aux_sym_3805 (aux_lem_9930 a) (aux_decl_667 J.I.fr.2.1 z))
    (aux_lem_14164 a (of_ring_hom_lem_100 z J.I.ok.2.2)) (aux_lem_2262 d (by rw [AuxNs4985, m.2, nonsing_inv_mul_cancel_right _ _ (det_lem_27 a)]))
  exact ⟨⟨_, J.aux_sym_3979, _, J.ha, V, _, I, J.aux_sym_4565, n⟩, y, (t.hm.1.aux_sym_4775 y).symm.trans s, β, E, ε, b, by rw [t.hm.2.1]; exact on, u,
    aux_lem_28918 h (aux_lem_28918 (aux_lem_30639 g c) (aux_lem_21491 (mul_assoc _ _ _).symm))⟩
theorem aux_sym_110 (m : g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149) (m' : g' ∈ aux_sym_4240 e k E₀) (o : z ∈ ringHomDef_110 J.I E₀ (g * g')) : aux_sym_995 J.U (ringHomDef_110 J.I E₀ g) z := by
  obtain ⟨J₁, y, q⟩ := κ.aux_sym_8248 r (aux_mem_lem_2149 κ.aux_sym_1573 m) o
  have i := det_lem_27 (aux_lem_8359 κ.aux_sym_1573 m'.1)
  rw [nonsing_inv_mul_cancel_left _ _ (det_lem_27 (aux_lem_8359 κ.aux_sym_1573 m))] at q
  have := κ.aux_sym_7983 r (s := g'⁻¹) q o (by rw [mul_nonsing_inv _ i]; exact κ.aux_decl_142 r ((aux_iff_lem_918.1 m').2 J₁ y q))
  rw [mul_nonsing_inv_cancel_right _ _ i] at this
  exact this.aux_decl_224 κ.aux_decl_88
end AuxStruct224

theorem aux_sym_5213 (aux_sym_7314 : auxDef_6781) (aux_sym_4847 : auxDef_12116) (aux_sym_5086 : aux_sym_7947) (el : aux_sym_8539) (eps : ringHomSumDef) (aux_sym_2674 : ringHomDef_31) (aux_sym_5134 : ringHomDef_172) (nb : aux_sym_4453) (span : auxDef_5261) (aux_sym_2150 : auxDef_8646) : auxDef_11142 :=
  aux_lem_24481 aux_sym_2150 <| aux_lem_24481 (aux_decl_203 ⟨aux_sym_7314, aux_sym_4847, aux_sym_5086, el, eps, aux_sym_2674, aux_sym_5134, nb, span⟩) <| aux_decl_580 fun D _ p _ e _ _ _ κ _ aux_sym_2150 k E₀ r => by
  refine ⟨fun g m g' m' => aux_iff_lem_918.2 ⟨aux_lem_4235 m.1 m'.1, fun J z o f v => κ.aux_sym_110 r m.1 m' o f fun y _ u => (aux_iff_lem_918.1 m).2 J y u f v⟩,
    fun g m h => aux_iff_lem_918.2 ⟨m, fun J z ⟨s, β, E, ε, b, on, u, c⟩ f v => v z s ⟨s, ?_⟩⟩, fun M aux_sym_3979 a ha U φ I aux_sym_4565 n z o θ y E c g m b t on u h => ?_⟩
  · obtain h | h := h
    · exact ⟨β, E, ε, b, on, u, aux_lem_28918 c (aux_sym_7422 ε h)⟩
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨θ, t', ht', b', q, w, h⟩ := (aux_sym_2150 F f).1 k g ⟨h, m.2⟩
    obtain ⟨d, -, hb⟩ := id b'
    refine ⟨β * θ⁻¹, E, t' * ε, aux_lem_27235 b (aux_lem_4445 b'), by rwa [← q, ← aux_lem_12298, mul_assoc, aux_eq_lem_14076 hb, mul_one], ?_,
      aux_lem_28918 c (aux_lem_28918 (aux_sym_7422 ε (aux_lem_28225 h)) (aux_lem_21491 (one_mul _).symm))⟩
    obtain ⟨t, rfl⟩ := aux_eq_lem_5265 ht
    obtain ⟨t', rfl⟩ := aux_eq_lem_5265 ht'.1
    have cm : aux_sym_4323 e (diagonal t') * diagonal t = diagonal t * aux_sym_4323 e (diagonal t') := by
      rw [show aux_sym_4323 e (diagonal t') = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
      exact commute_diagonal _ _
    rw [aux_sym_561, aux_eq_lem_12289, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ E, Matrix.mul_assoc _ _ (aux_decl_38 β), u, ← Matrix.mul_assoc, cm,
      Matrix.mul_assoc _ _ (aux_sym_4323 e F), ← aux_sym_561, ← w]
    simp only [Matrix.mul_assoc, aux_eq_lem_4216 hb, Matrix.mul_one]
  let J : aux_sym_8064 e k := ⟨M, aux_sym_3979, a, ha, U, φ, I, aux_sym_4565, n⟩
  obtain ⟨s, o⟩ := (aux_iff_lem_129 (J := J)).1 o
  have i := det_lem_27 (aux_lem_8359 κ.aux_sym_1573 m)
  obtain ⟨x, -, q, L⟩ := o.aux_decl_243 (κ.trans (J := J) (J' := J) (h := g⁻¹) (g' := 1 * g⁻¹) s s b on (t.symm ▸ on) u
    (aux_lem_28918 (aux_lem_21491 (by rw [mul_assoc g, nonsing_inv_mul_cancel_left _ _ i])) (aux_lem_30639 g⁻¹ h)) (aux_lem_21491 (by rw [mul_one, one_mul])) (κ.aux_decl_142 r o))
  exact aux_iff_lem_918.2 ⟨m, fun J' z' o' => mul_nonsing_inv _ i ▸ (κ.aux_sym_7983 r q o' L).aux_decl_224 κ.aux_decl_88⟩

end aux_sym_6671.aux_sym_6390.AuxNs3383
