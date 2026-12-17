import Proofs.Matrix.MatrixRingHomZmodIff
import Proofs.Matrix.MatrixFinsetCard14
import Proofs.MvPolynomial.MvpolyMatrixDetDefs12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_5458 auxDef_8790 AuxStruct121)
section
variable {n l m : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
theorem mem_of_ring_hom_lem_11 {Λ : aux_sym_5566.AuxStruct24 l} (h2 : IsUnit (2 : A)) (φ : A →+* B) {g : aux_sym_5046 n A} (h : g ∈ aux_sym_5566.G H Λ ⊤) : g.map φ ∈ aux_sym_5566.G H Λ ⊤ :=
  (sup_le (aux_sym_5566.aux_sym_10381 fun ν u _ _ => Submonoid.mem_comap.2 ((aux_sym_5566.aux_sym_10593 φ ν u).symm ▸ aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 ν trivial trivial)))
    (aux_sym_5566.aux_sym_2393 fun i a b x _ => Submonoid.mem_comap.2 ((aux_sym_5566.aux_sym_1708 φ h2 i x).symm ▸ aux_sym_5566.aux_mem_lem_2281 a b trivial)) :
      aux_sym_5566.G H Λ ⊤ ≤ (aux_sym_5566.G H Λ ⊤).comap φ.mapMatrix) h
theorem of_ring_hom_lem_90 {a : AuxStruct76 n m R} (f : A →+* B) {π : A} {x x' : R →+* A} {Y} (h : aux_sym_6522 H a (Ideal.span {π}) x x' Y) :
    aux_sym_6522 H a (Ideal.span {f π}) (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨u, q, v, w⟩ := h
  have l : Ideal.span {π} ≤ (Ideal.span {f π}).comap f := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun g => by simpa only [Ideal.mem_comap, map_sub, RingHom.comp_apply] using l (u g), f ∘ q, fun J => by
    simpa only [map_nsmul, map_prod, map_pow, map_sub, RingHom.comp_apply, Function.comp_apply] using congrArg f (v J), fun k => (w k).mono fun N t i j => ?_⟩
  simpa only [Ideal.mem_comap, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, RingHom.comp_apply, Function.comp_apply] using
    ((Ideal.pow_right_mono l k).trans (Ideal.le_comap_pow f k)) (t i j)
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q P' Q' : aux_sym_3628 e} {y y' : aux_sym_3583 D.n ℝ}
  {a u η : aux_sym_5046 D.n (aux_sym_1633 p)} {c : AuxStruct121 e.w C e.s 3} {h : aux_sym_5046 e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (P P' τ τ') in
def aux_sym_3535 : Prop := ∃ c ∈ e.𝒜 3, ∃ x y a E y' u E', ∃ h : aux_sym_5046 e.s.N ℂ, Eq P ⟨y, a, h * E⟩ ∧ a ∈ aux_sym_2902 D p ∧ c.aux_sym_7508 x y E ∧ aux_sym_1861 C y y' u τ ∧
  c.aux_sym_7508 (τ'.comp x) y' E' ∧ Eq ⟨y', u * a, h.map τ * E'⟩ P'
theorem aux_lem_11961 (s : aux_sym_8668 τ P P') (t : Eq P' Q') : aux_sym_8668 τ P Q' :=
  let ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s; ⟨c, x, x', h, u, aux_sym_4737 v t, w, y', k, k', E, m, l, aux_lem_291 r t⟩
theorem aux_lem_12270 {x} (u : aux_sym_6738 P c x h) (g) : aux_sym_6738 (P.aux_sym_53 g) c x (g.map e.K.subtype * h) :=
  let ⟨_, _, _, w, k, o⟩ := aux_mem_lem_1410 u; aux_sym_4421 u.1 (by rw [Matrix.mul_assoc]; exact aux_lem_30535 w g) k o
theorem of_ring_hom_complex_lem_81 (s : aux_sym_8668 τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (g) : aux_sym_8668 τ (P.aux_sym_53 g) (P'.aux_sym_53 (g.map ψ)) := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  refine ⟨c, x, x', _, aux_lem_12270 u g, ?_, w, y', k, k', _, m, l, aux_lem_30535 r _⟩
  rw [Matrix.map_mul, show (g.map e.K.subtype).map τ = (g.map ψ).map e.K.subtype from Matrix.ext fun i j => (co _).symm]
  exact aux_lem_12270 v _
variable (h3 : 3 < p) (fn : auxDef_5492) (G : AuxStruct77 e τ τ')
include h3 fn G
theorem aux_lem_3724 (s : aux_sym_8668 τ P P') (t : aux_sym_10607 P.y P.a y a) (m : aux_sym_1861 C y y' u τ) : aux_sym_10607 P'.y P'.a y' (u * a) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, k, l, r⟩ := s; (aux_lem_21268 r).symm.trans (aux_lem_11564 h3 fn t (G.aux_sym_9440 h3 k l) m)
theorem aux_lem_12279 (s : aux_sym_3535 P P' τ τ') (s' : aux_sym_3535 Q Q' τ τ') (t : Eq P Q) : Eq P' Q' := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, -, o, r, o', v⟩ := s
  obtain ⟨c₁, m₁, x₁, y₁, a₁, E₁, h_step_11537, u₁, E₁', h₁, w₁, -, o₁, r₁, h_step_25023, v₁⟩ := s'
  obtain ⟨d, cd, α, hk, (rfl : y₁ = aux_sym_79 α y), (rfl : a₁ = aux_sym_4055 p α * a), f⟩ := aux_lem_291 (aux_lem_8412 w) (aux_lem_291 t w₁)
  obtain ⟨k, -, -, j⟩ := of_coprime_lem_9 h3 m m₁ cd hk o o₁
  obtain rfl : h = h₁ * k.map e.w.V.subtype :=
    eq_of_complex_lem_511 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [j, Matrix.mul_assoc])))
  obtain ⟨β, hk', rfl, q⟩ := aux_eq_lem_13768 h3 fn hk r r₁
  refine aux_lem_291 (aux_lem_8412 v) (aux_lem_291 ⟨d, cd, β, hk', rfl, ?_, ?_⟩ v₁)
  · change u₁ * _ = _ * (u * a)
    rw [← mul_assoc, ← q, mul_assoc]
  · change _ * E₁' * _ = _ * E'
    rw [Matrix.mul_assoc, G.sg c m c₁ m₁ d α β x x₁ y y' u u₁ E E₁ E' E₁' _ hk o o₁ r r₁ q o' h_step_25023 j, Matrix.map_mul, Matrix.mul_assoc]
theorem aux_lem_6358 (s : aux_sym_8668 τ P P') : aux_sym_3535 P P' τ τ' := by
  obtain ⟨c, x, x', h, u, v, w, -⟩ := id s
  obtain rfl : x' = τ'.comp x := RingHom.ext fun f => Subtype.ext ((w f).trans (G.co _).symm)
  obtain ⟨y, a, E, t, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨z, b, F, t', k', o'⟩ := aux_mem_lem_1410 v
  obtain ⟨y', j, r⟩ := G.ex (aux_mem_lem_249 (aux_lem_8419 o))
  obtain ⟨γ, g, (rfl : z = _), (rfl : b = _)⟩ := ((aux_lem_3724 h3 fn G s (aux_lem_21268 t) r).symm.trans (aux_lem_21268 t')).aux_sym_5807 h3 (aux_lem_15787 r.1 k) k'
  exact ⟨c, u.1, x, y, a, E, y', j, _, h, t, k.1, o, r, aux_lem_19496 g o', aux_lem_291 (aux_lem_26411 g rfl rfl (Matrix.mul_assoc _ _ _)) (aux_lem_8412 t')⟩
theorem aux_exists_lem_379 {x} (u : aux_sym_6738 P c x h) : ∃ P', aux_sym_8668 τ P P' ∧ aux_sym_6738 P' c (τ'.comp x) (h.map τ) := by
  obtain ⟨y, a, E, t, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', j, r⟩ := G.ex (aux_mem_lem_249 (aux_lem_8419 o))
  obtain ⟨E', o'⟩ := G.on u.1 o r
  obtain ⟨z, i, r'⟩ := G.ex (aux_mem_lem_249 u.2.1.1)
  obtain ⟨F, s⟩ := aux_exists_lem_265 (P := ⟨y', j * a, h.map τ * E'⟩) (aux_lem_11564 h3 fn (aux_lem_21268 t) r' r)
  obtain ⟨-, w, m, l⟩ := r'
  have v := aux_sym_4421 (h := h.map τ) u.1 aux_lem_10780 (aux_lem_15787 r.1 k) o'
  exact ⟨_, ⟨c, x, _, h, u, v, fun f => G.co _, z, w, i, F, m, l, s⟩, v⟩
theorem aux_lem_21718 (s : aux_sym_8668 τ P P') (s' : aux_sym_8668 τ Q Q') (t : Eq P Q) : Eq P' Q' := aux_lem_12279 h3 fn G (aux_lem_6358 h3 fn G s) (aux_lem_6358 h3 fn G s') t
theorem aux_lem_11064 {x} (s : aux_sym_8668 τ P P') (u : aux_sym_6738 P c x h) : aux_sym_6738 P' c (τ'.comp x) (h.map τ) :=
  let ⟨_, r, v⟩ := aux_exists_lem_379 h3 fn G u; aux_sym_4737 v (aux_lem_21718 h3 fn G r s aux_lem_10780)
theorem aux_lem_8213 (n : aux_sym_349 D p) (s : aux_sym_8668 τ P P') (g : η ∈ aux_sym_2902 D p) : aux_sym_8668 τ (P.aux_decl_212 η) (P'.aux_decl_212 η) := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, k, o, r, o', v⟩ := aux_lem_6358 h3 fn G s
  obtain ⟨_, _, _, t⟩ := aux_lem_30891 h3 n m (aux_lem_11999 w η) (aux_mem_lem_2510 k g) o
  obtain ⟨_, s', -⟩ := aux_exists_lem_379 h3 fn G t
  exact aux_lem_11961 s' (aux_lem_12279 h3 fn G (aux_lem_6358 h3 fn G s') ⟨c, m, x, y, a * η, E, y', u, E', h, aux_lem_11999 w η, aux_mem_lem_2510 k g, o, r, o',
    by rw [← mul_assoc]; exact aux_lem_11999 v η⟩ aux_lem_10780)
theorem aux_lem_31481 (s : aux_sym_8668 τ P P') (s' : aux_sym_8668 τ Q Q') (t : aux_sym_22 P Q) : aux_sym_22 P' Q' := by
  obtain ⟨P₁, Q₁, w, w', k, t⟩ := t
  obtain ⟨_, _, _, _, u, -⟩ := id s
  obtain ⟨_, _, _, _, u', -⟩ := id s'
  obtain ⟨y', i, r⟩ := G.ex (aux_mem_lem_249 (aux_lem_16292 w u.2.1).1)
  obtain ⟨z', j, r'⟩ := G.ex (aux_mem_lem_249 (aux_lem_16292 w' u'.2.1).1)
  refine aux_lem_19898 (aux_lem_3724 h3 fn G s (aux_lem_21268 w) r) (aux_lem_3724 h3 fn G s' (aux_lem_21268 w') r') (aux_lem_15787 r.1 k) fun M m c => ?_
  obtain ⟨γ, g, sp, cg⟩ := t M m c
  obtain ⟨z, v, r₁, q⟩ := G.aux_sym_378 h3 m c r' (aux_mem_lem_249 (aux_lem_7191 sp))
  have h_step_45020 := aux_lem_15787 (aux_mem_lem_1566 h3 (aux_mem_lem_2415 g)) k
  obtain ⟨γ', g', rfl, f⟩ := (aux_lem_11564 h3 fn ⟨1, _, Nat.coprime_one_left p, aux_lem_11085 g, (aux_eq_lem_2869 _ _).symm, rfl⟩ r r₁).aux_sym_5807 h3 (aux_lem_15787 r.1 k)
    (aux_lem_15787 r₁.1 h_step_45020)
  exact ⟨γ', g', G.sp M m c _ _ _ _ v j r₁ r' q sp, f ▸ aux_lem_30736 (aux_lem_707 (fun _ => aux_lem_12701 h_step_45020) q) (aux_lem_25963 (fun _ => aux_lem_12701 r'.1) cg)⟩
theorem aux_lem_3072 (s : aux_sym_8668 τ P P') (s' : aux_sym_8668 τ Q Q') (t : aux_sym_7106 P Q) : aux_sym_7106 P' Q' := by
  obtain ⟨r, c, x, x', h, φ, π, Y, u, v, w, t⟩ := t
  refine ⟨aux_lem_31481 h3 fn G s s' r, c, _, _, _, φ, τ' π, Y.map τ', ?_, aux_lem_11064 h3 fn G s' v, by rwa [G.co, G.nu], of_ring_hom_lem_90 τ' t⟩
  rw [show (Y.map τ').map e.w.V.subtype = (Y.map e.w.V.subtype).map τ from Matrix.ext fun i j => G.co _, ← Matrix.map_mul]
  exact aux_lem_11064 h3 fn G s u
theorem aux_lem_2996 (G' : AuxStruct77 e τ₂ τ₂') (s : aux_sym_8668 τ P P') (s' : aux_sym_8668 τ₂ P' Q') : aux_sym_8668 (τ.trans τ₂) P Q' := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  have t := G.aux_sym_9440 h3 m l
  obtain ⟨z, j, t'⟩ := G'.ex t.X.2
  obtain ⟨F, f⟩ := aux_exists_lem_265 (aux_lem_3724 h3 fn G' s' (aux_lem_21268 r).symm t').symm
  obtain ⟨-, k₂, m₂, l₂⟩ := t.mul t'
  exact ⟨c, x, _, h, u, aux_lem_11064 h3 fn G' s' v, fun f => (G'.co _).trans (congrArg τ₂ (w f)), z, k₂, _, F, m₂, l₂, by
    rw [mul_assoc]; exact f⟩
theorem of_ring_hom_complex_lem_27 (s : aux_sym_8668 τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (cm : ∀ a, ψ (e.σ a) = e.σ (ψ a)) {h b} (t : aux_sym_7954 P h b) :
    aux_sym_7954 P' (h.map ψ) (b.map ψ) := by
  obtain ⟨g, c, x, u, φ, _, l, ⟨Y, t, rfl⟩, f⟩ := t
  let χ : e.W →+* e.W := (ψ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
    (e.aux_sym_3482 _).2 (((congrArg e.v.ν (co a)).trans (G.nu _)).trans_le ((e.aux_sym_3482 _).1 a.2))
  have t' := of_ring_hom_lem_90 χ t
  rw [map_natCast, show χ.comp (e.ringHomDef_149.comp x) = e.ringHomDef_149.comp (χ.comp x) from RingHom.ext fun r => Subtype.ext (cm _)] at t'
  refine ⟨mem_of_ring_hom_lem_11 two_ne_zero.isUnit ψ.toRingHom g, c, χ.comp x, ?_, φ, _, l, ⟨_, t', Matrix.map_mul (f := χ)⟩, ?_⟩
  · rw [show e.ι.comp (χ.comp x) = τ'.comp (e.ι.comp x) from RingHom.ext fun r => Subtype.ext ((co _).trans (G.co (e.ι (x r))).symm),
      show (h.map ψ).map e.K.subtype = (h.map e.K.subtype).map τ from Matrix.ext fun i j => co _]
    exact aux_lem_11064 h3 fn G s u
  have := congrArg (Matrix.map · ψ) f
  simp only [Matrix.map_mul (f := ψ)] at this
  rw [show (h.map ψ).map e.σ = (h.map e.σ).map ψ from Matrix.ext fun i j => (cm _).symm]
  exact this.trans (Matrix.ext fun i j => (map_mul ψ _ _).trans (congrArg (· * _) (map_natCast ψ p)))
omit h3 fn G
theorem aux_sym_2177 (grp : auxDef_14198) (fn : auxDef_5492) : ringHomDef_156 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, aux_sym_8878, aux_sym_2249, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := aux_lem_33386 h3 fn aux_sym_2249
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (aux_exists_lem_379 h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨aux_lem_21718 h3 fn G s s', aux_lem_31481 h3 fn G s s', aux_lem_3072 h3 fn G s s'⟩, fun η g => aux_lem_8213 h3 fn G (of_coprime_lem_7 aux_sym_8878) s (G2 g),
    of_ring_hom_complex_lem_81 s _ (co f), fun P'' s' => by rw [pow_succ']; exact aux_lem_2996 h3 fn G G' s s', fun h b => of_ring_hom_complex_lem_27 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
theorem aux_sym_9205 (grp : auxDef_14198) (fn : auxDef_5492) : auxDef_8778 := fun D C g aux_sym_10991 =>
  let ⟨c, _, grp⟩ := grp D C g aux_sym_10991
  ⟨c + 3, by omega, fun p _ e he hc f => let ⟨_, G⟩ := (aux_lem_33386 (by omega) fn (grp p e he (by omega)).2.2.2.1).2 f; G.aux_sym_5702⟩

end aux_sym_6671.aux_sym_4504.A
