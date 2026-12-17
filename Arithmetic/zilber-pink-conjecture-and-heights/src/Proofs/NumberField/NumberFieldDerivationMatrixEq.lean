import Proofs.NumberField.NumberFieldDerivationPoly4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs2828
open Matrix NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 aux_sym_9640
open Subring (inclusion)

theorem aux_decl_138 {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : f = g) (a : A) : f a = g a := RingHom.congr_fun h a
theorem aux_lem_184 (aux_sym_8713 : finsetDef_40) {D : AuxStruct54} {d L : ℕ} (𝓗 : Set (aux_sym_5046 D.n ℚ)) (h : ∀ α ∈ 𝓗, aux_sym_10430 D D d α) (l : AuxNs1460 L) : ∃ (I : Type) (_ : Finite I)
    (α : I → aux_sym_5046 D.n ℚ), (∀ i, α i ∈ 𝓗) ∧ ∀ β ∈ 𝓗, ∃ i, ∃ γ ∈ D.aux_sym_5807 L, β = aux_sym_3395 γ.1 * α i := by
  obtain ⟨𝒮, k⟩ := (aux_sym_8713 D).2.2.1 d L l
  choose α a γ b c using fun i : {β : 𝒮 // ∃ α ∈ 𝓗, ∃ γ ∈ D.aux_sym_5807 L, α = aux_sym_3395 γ.1 * β} => i.2
  refine ⟨_, inferInstance, α, a, fun β m => ?_⟩
  obtain ⟨β₀, u, g, w, e⟩ := k β (h β m)
  exact ⟨⟨⟨β₀, u⟩, β, m, g, w, e⟩, _, mul_mem w (inv_mem (b _)), by rw [c, ← mul_assoc, ← aux_lem_23664, inv_mul_cancel_right]; exact e⟩
theorem aux_sym_196 {n : ℕ} (h : n ≠ 0) (V : ValuationSubring ℂ) : ∃ (ζ : V) (ω : aux_sym_4014), IsPrimitiveRoot ζ n ∧ ω.1 = ζ :=
  have k := Complex.isPrimitiveRoot_exp n h
  have i := k.isIntegral h.bot_lt
  ⟨⟨_, AuxNs462.T.mem_of_alg_hom_lem_6 (R := ℤ) i V fun n => by simp⟩, ⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩,
    .of_map_of_injective (f := V.subtype) k Subtype.val_injective, rfl⟩
theorem aux_lem_19496 {p L : ℕ} [Fact p.Prime] {v : aux_sym_360 p} {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {a : AuxStruct121 v C s L} {γ x y E} (g : γ ∈ D.aux_sym_5807 L)
    (h : a.aux_sym_7508 x (aux_sym_47 γ y) E) : a.aux_sym_7508 x y (E * aux_decl_38 (aux_sym_3395 γ.1)) :=
  ((a.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, by rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324], by
    rw [← complex_eq_lem_569, Matrix.mul_assoc, ← aux_eq_lem_12289, ← aux_lem_23664, mul_inv_cancel, Units.val_one, aux_sym_1308, aux_eq_lem_8533, Matrix.mul_one]⟩
section
variable {N m : ℕ} {a b c d : aux_sym_5046 N ℂ} {r : ℂ} {E E' : Matrix (Fin N) (Fin m) ℂ} {q : aux_sym_5046 m ℂ}
theorem aux_decl_370 (h : r • (a * b) = c * d) (t : E' * q = b * E) : r • (a * E' * q) = c * (d * E) := by
  rw [Matrix.mul_assoc, t, ← Matrix.mul_assoc, ← Matrix.smul_mul, h, Matrix.mul_assoc]
theorem aux_decl_336 (h : E.rank = N) (t : a * E = b * E) : a = b := by
  obtain ⟨X, h⟩ := aux_eq_lem_11627 h
  rw [← mul_one a, ← h, ← Matrix.mul_assoc, t, Matrix.mul_assoc, h, mul_one]
end

theorem aux_sym_6327 (aux_sym_5310 : derivationRingHomDef_4) (aux_sym_1508 : auxDef_13631) (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_7045 : auxDef_13510) (aux_sym_8713 : finsetDef_40) (aux_sym_8472 : auxDef_5913) (pt : AuxNs189) (reg : auxDef_9754) (aux_sym_868 : complexDef_492) (aux_sym_6101 : ringHomSubringDef_5)
    (sat : auxDef_6004) : aux_sym_10324 := fun D C s K W _ H N A p _ v P _ _ M _ a ⟨R, _, δ, ι, h⟩ a' ⟨R', _, δ', ι', h'⟩ e o α₀ => by
  obtain ⟨I, _, α, hα, rep⟩ := aux_lem_184 aux_sym_8713 (AuxNs2220 v D (3 * M) e o α₀) (fun _ m => m.1) δ.aux_sym_8942.aux_sym_10587.1
  obtain ⟨_, _, un, q, aux_sym_8218, aux_sym_2030⟩ := aux_sym_7565 A P aux_sym_7045 sat h
  obtain ⟨_, _, -, q', h_step_16795, pn'⟩ := aux_sym_7565 A P aux_sym_7045 sat h'
  have cn := Nat.Coprime.mul_left aux_sym_8218 h_step_16795
  have n0 : q * q' ≠ 0 := fun z => P.pr.1.ne_one (by simpa [z] using cn)
  have p0 : ∀ (F : Type) [Field F] [CharZero F], IsUnit (p : F) := fun F _ _ => .mk0 _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)
  obtain ⟨ζ, ω, h_step_33665, hω⟩ := aux_sym_196 n0 v.V
  have aux_sym_9003 : ω ^ (q * q') = 1 := Subtype.ext ((congrArg (· ^ _) hω).trans (congrArg Subtype.val h_step_33665.pow_eq_one))
  obtain ⟨aux_sym_5370, hd, hW⟩ := aux_sym_3308 A aux_sym_1508 aux_sym_3403 δ.aux_sym_8942.aux_sym_4369
  obtain ⟨h_step_29712, hd', -⟩ := aux_sym_3308 A aux_sym_1508 aux_sym_3403 δ'.aux_sym_8942.aux_sym_4369
  obtain ⟨B₀, _, pr, μ, μ', ρ, c, c', w, d₀, z, aux_sym_10007⟩ := aux_sym_490 A (fun i => (hα i).1) δ.aux_sym_8942.le δ'.aux_sym_8942.le (fun l a => hW l a ▸ (aux_sym_5370 l a).2) hd' n0 aux_sym_9003
  have aux_sym_1403 := z.aux_decl_92 A δ.aux_sym_8942.le δ'.aux_sym_8942.le fun i => (hα i).1
  have op := fun i => z.aux_decl_385 A i δ.aux_sym_8942.le δ'.aux_sym_8942.le reg aux_sym_10007 (hα i).1 δ.aux_sym_8942.aux_sym_10587 δ'.aux_sym_8942.aux_sym_10587
  have aux_sym_3055 : w ^ (q * q') = 1 := sub_eq_zero.1 (z.inj _ fun i => by rw [map_sub, map_pow, z.aux_sym_4542, ← map_pow, aux_sym_9003, map_one, map_one, sub_self])
  have aux_sym_1254 : ∀ l k, d₀ l (w ^ k) = 0 := fun l k => by
    rw [Derivation.leibniz_pow, z.inj (d₀ l w) fun i => (z.aux_sym_5355 i l w).trans (aux_eq_zero_lem_1720 _ n0 (by rw [← map_pow, aux_sym_3055, map_one])), smul_zero, smul_zero]
  obtain ⟨Q, _, η, β, η', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_6921, dq⟩ := ring_hom_complex_eq_zero_lem aux_sym_5310 (ι.comp δ.lam) μ (ι'.comp δ'.lam) μ' (fun o : aux_sym_1797 a (q * q') ζ => o.1.1)
    (fun o => w ^ o.1.2) (fun o : aux_sym_1797 a' (q * q') ζ => o.1.1) fun o => w ^ o.1.2
  have u : IsUnit (p : Q) := map_natCast (β.comp ρ) p ▸ (p0 ℚ).map (β.comp ρ)
  have l1 : ∀ b, β (μ b) ∈ subringDef_30 p (η.range ⊔ η'.range) := fun b => aux_le_lem_8762 (le_sup_left (a := η.range) ⟨_, aux_decl_138 e1 b⟩)
  have aux_sym_1247 : ∀ b, β (μ' b) ∈ subringDef_30 p (η.range ⊔ η'.range) := fun b => aux_le_lem_8762 (le_sup_right (a := η.range) ⟨_, aux_decl_138 e2 b⟩)
  have aux_sym_2187 : ∀ b, β (ρ b) ∈ subringDef_30 p (η.range ⊔ η'.range) := fun r => by
    obtain ⟨k, n, t, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_nz p P.pr.1.ne_one
    obtain ⟨t, g⟩ := (aux_lem_27703 h.cp.2.1 (mt Int.natCast_dvd_natCast.1 t) (b := n) (by simp)).exists_right_inv
    have x := congrArg (β.comp ρ) r.mul_den_eq_num
    have g := congrArg η g
    simp only [e, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, map_intCast, map_one, RingHom.comp_apply] at x g
    exact ⟨k, le_sup_left (a := η.range) ⟨r.num * t, by rw [map_mul, map_intCast]; linear_combination p ^ k * β (ρ r) * g - η t * x⟩⟩
  have it : ∀ b, IsIntegral (subringDef_30 p (η.range ⊔ η'.range)) (β b) := fun b => (aux_lem_28422 z.inj (P := (subringDef_30 p (η.range ⊔ η'.range)).comap β) fun i =>
    aux_le_lem_3048 (S' := .map (pr i) _) (sup_le (sup_le (b := W.pS _ _) (fun a m => aux_le_lem_7668 ⟨_, l1 ⟨a, m⟩, aux_decl_138 (z.m i) _⟩) fun _ ⟨a, m, e⟩ =>
      aux_le_lem_7668 ⟨_, aux_sym_1247 ⟨a, m⟩, (aux_decl_138 (z.m' i) _).trans e⟩) (aux_le_lem_246 fun r => ⟨_, aux_sym_2187 r, eq_ratCast ((pr i).comp ρ) r⟩))
      ((op i).1 ⟨b, rfl⟩)).map_of_comp_eq ((β.comp (Subring.subtype _)).codRestrict _ fun a => a.2) β rfl
  obtain ⟨B, j, j', rfl, rfl, fin, h_step_45774, all, h_step_10505⟩ := order u η η' (fun o : Option (_ × _) => β (o.elim c' fun x => c x.1 x.2)) (β w)
    (fun _ => it _) (IsIntegral.of_pow n0.bot_lt (by rw [← map_pow, aux_sym_3055, map_one]; exact isIntegral_one)) fun T l g t b =>
      (aux_sym_6595.ge.trans (sup_le (sup_le ((le_sup_left.trans aux_le_lem_8762).trans l) fun _ ⟨b, e⟩ => e ▸ aux_sym_10007 (T.comap β) (fun a => l (l1 a))
        (fun a => l (aux_sym_1247 a)) (fun a => l (aux_sym_2187 a)) (fun a b => g (some (a, b))) (g none) t b) ((le_sup_right.trans aux_le_lem_8762).trans l))) trivial
  clear l1 aux_sym_1247 aux_sym_2187 it aux_sym_6595
  have f1 : β.comp (μ.comp (inclusion δ.aux_sym_8942.le)) = (B.subtype.comp j).comp (ι.comp δ.φ) := congrArg (·.comp (inclusion δ.aux_sym_8942.le)) e1.symm
  have f2 : β.comp (μ'.comp (inclusion δ'.aux_sym_8942.le)) = (B.subtype.comp j').comp (ι'.comp δ'.φ) := congrArg (·.comp (inclusion δ'.aux_sym_8942.le)) e2.symm
  have gi := (aux_lem_110 (aux_lem_110 δ.iso ι) (B.subtype.comp j)).1
  obtain ⟨fl, li, aux_sym_8806⟩ := aux_sym_7961.P.aux_lem_32956 s _ _ _ Q _ _ _ _ d₀ c β _ _ (aux_lem_27144 (A.aux_sym_4369 _).2.2.1 (β.comp (μ.comp (inclusion δ.aux_sym_8942.le)))) aux_sym_1403 (f1 ▸ gi)
    (f2 ▸ (aux_lem_110 (aux_lem_110 δ'.iso ι') (B.subtype.comp j')).1)
  rw [f1, f2] at aux_sym_8806
  obtain ⟨k, aux_sym_519, aux_sym_4538⟩ : ∃ (k : ℕ) (aux_sym_519 : aux_sym_5046 s.N B), aux_sym_519.map B.subtype = ((p ^ k : ℕ) : Q) • ((δ'.g.map ι').map (B.subtype.comp j') * c.map β *
      ((δ.g.map ι).map (B.subtype.comp j))⁻¹) := by
    generalize (_ : aux_sym_5046 s.N Q) * (_ : aux_sym_5046 s.N Q) = g
    obtain ⟨k, t⟩ := aux_sym_4795 fun x : _ × _ => all (g x.1 x.2)
    exact ⟨k, of fun a b => ⟨_, t (a, b)⟩, Matrix.ext fun a b => congrArg (· * g a b) (Nat.cast_pow p k).symm⟩
  have cm : ∀ x : Q →+* ℂ, (p : ℂ) ^ k • (δ'.g.map ((x.comp (B.subtype.comp j')).comp ι') * c.map (x.comp β)) =
      aux_sym_519.map (x.comp B.subtype) * δ.g.map ((x.comp (B.subtype.comp j)).comp ι) := fun x => by
    have := congrArg (fun g => (g * (δ.g.map ι).map (B.subtype.comp j)).map x) aux_sym_4538
    simp only [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 gi.1)] at this
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, map_natCast, Nat.cast_pow] at this
    exact this.symm
  have h_step_7809 : ∀ {F : Type} [Field F] {i} {ε : (pr i).range →+* F} {x : Q →+* F}, ε.comp (pr i).rangeRestrict = x.comp β →
      ∀ (b : (pr i).range) m, ε b = x (j (ι (δ.φ ⟨b.1, m⟩))) := fun t b m => (congrArg _ (Subtype.ext (aux_decl_138 (z.m _) ⟨b.1, δ.aux_sym_8942.le m⟩).symm)).trans
    ((aux_decl_138 t _).trans (congrArg _ (aux_decl_138 f1 ⟨b.1, m⟩)))
  have al : ∀ b, (b ∈ Set.range (j' ∘ a'.t) ∨ ∃ r r', b = aux_sym_519 r r') → ∀ (F : Type) [Field F] [CharZero F] (x : B →+* F),
      IsAlgebraic (x.comp j).range (x b) := fun b m F _ _ x => by
    obtain ⟨y, rfl⟩ := ring_hom_eq_lem_59 u all x (p0 F)
    let y' := (algebraMap F (AlgebraicClosure F)).comp y
    let T := aux_sym_4306 ((y.comp B.subtype).comp j).range (AlgebraicClosure F)
    have m1 : ∀ r, y' (j r) ∈ T := fun r => (isAlgebraic_algebraMap (A := F) (((y.comp B.subtype).comp j).rangeRestrict r)).algebraMap
    obtain ⟨i, ε, t⟩ := aux_sym_111 z.inj (y'.comp β)
    have aux_sym_1112 : ∀ b, y' (β b) ∈ T := fun b => (congrArg (· ∈ T) (aux_decl_138 t b)).mp (mem_of_ring_hom_subfield_lem_2 (op i).2 (z.aux_sym_60 i).2.2
      (fun l => (z.aux_sym_60 i).1 (δ.aux_sym_8942.le (A.aux_mem_lem_1739 l))) ε T (fun _ => aux_mem_lem_174) (fun l => (congrArg (· ∈ T) (h_step_7809 t ⟨_, _⟩ (A.aux_mem_lem_1739 l))).mpr (m1 _)) _)
    have aux_sym_9946 : ∀ r, y' (j' (ι' r)) ∈ T := fun r => aux_mem_lem_174 (aux_lem_24507 aux_sym_5310 δ'.aux_sym_8744.1 ((y'.comp (B.subtype.comp j')).comp ι') T
      (fun l => (congrArg (y' · ∈ T) (aux_decl_138 f2 _)).mp (aux_sym_1112 _)) r)
    refine (isAlgebraic_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).1 (show y' b ∈ T from ?_)
    obtain ⟨l, rfl⟩ | ⟨r, r', rfl⟩ := m
    · exact (congrArg (fun r => y' (j' r) ∈ T) (h'.t l).1).mpr (aux_sym_9946 _)
    rw [← eq_of_ring_hom_lem_87 (aux_lem_110 δ.iso ι).1.1] at aux_sym_4538
    refine (congrArg (y' · ∈ T) (congrFun₂ aux_sym_4538 r r')).mpr (mul_mem (natCast_mem (T.toSubring.comap y') _)
      (mem_of_matrix_subring_lem_2 (mem_of_matrix_subring_lem_2 ?_ ?_) ?_ r r'))
    exacts [fun _ _ => aux_sym_9946 _, fun _ _ => aux_sym_1112 _, fun _ _ => m1 _]
  refine ⟨B, _, j, j', ⟨_, h_step_45774⟩, ζ, k, aux_sym_519, ⟨fin, _, cn, Subtype.ext ((map_pow β _ _).symm.trans (aux_sym_3055 ▸ map_one β)), h_step_33665.pow_eq_one⟩,
    fun x x' Γ => ⟨?_, ?_⟩, Nat.cast_pow (α := B) p k ▸ (eq_of_subring_lem aux_sym_4538).1 fl li, fun i => ?_, fun b m => ⟨aux_sym_9247 j b (al b m), al b m⟩,
    fun i₀ f co F _ _ O x aux_sym_8180 => ?_⟩
  · rintro ⟨x, aux_sym_5634, rfl, rfl, rfl⟩
    obtain ⟨y, hy⟩ := ring_hom_eq_lem_59 u all (aux_sym_5049 v x) (p0 ℂ)
    obtain ⟨i, ε, t⟩ := aux_sym_111 z.inj (y.comp β)
    have t1 : (y.comp β).comp μ = (aux_sym_5049 v ((x.comp j).comp ι)).comp δ.lam :=
      (congrArg y.comp e1.symm).trans (congrArg (RingHom.comp · (j.comp (ι.comp δ.lam))) hy)
    have t2 : (y.comp β).comp μ' = (aux_sym_5049 v ((x.comp j').comp ι')).comp δ'.lam :=
      (congrArg y.comp e2.symm).trans (congrArg (RingHom.comp · (j'.comp (ι'.comp δ'.lam))) hy)
    have r : ∀ (b : B) k, b.1 = β (w ^ k) → x b = ζ ^ k := fun b k t => by
      rw [← aux_sym_5634, ← map_pow]; exact congrArg x (Subtype.ext (t.trans (map_pow β w k)))
    obtain ⟨γ, m, y', g, g', t⟩ := z.aux_decl_16 A P pt aux_sym_8472 aux_sym_868 δ.aux_sym_8942 δ'.aux_sym_8942 δ.aux_sym_1175 (hα i) (op i).2 ε t
      (fun b c t => (aux_decl_138 t1 b).trans (aux_sym_2030 _ ζ n0 (dvd_mul_right _ _) h_step_33665 (x.comp j) (fun o => r _ _ (aux_sym_7858 o)) b c t))
      fun b c t => (aux_decl_138 t2 b).trans (pn' _ ζ n0 (dvd_mul_left _ _) h_step_33665 (x.comp j') (fun o => r _ _ (aux_sym_755 o)) b c t)
    refine ⟨γ, m, y', _, _, (h.on _ _ _).2 ⟨(t1 ▸ g :), rfl⟩, (h'.on _ _ _).2 ⟨(t2 ▸ g' :), rfl⟩, ?_⟩
    have := aux_decl_370 (cm y) t
    rwa [← RingHom.comp_assoc, ← RingHom.comp_assoc, hy] at this
  · rintro ⟨γ, m, y, E, E', b, b', t⟩
    obtain ⟨i, γ, g, rfl⟩ := rep γ m
    rw [aux_lem_12298, aux_eq_lem_2869] at b'
    obtain ⟨g, e'⟩ := (h'.on _ _ _).1 (aux_lem_19496 g b')
    obtain ⟨x₀, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := z.ev A i δ.aux_sym_8942.le δ'.aux_sym_8942.le aux_sym_10007 (hα i).1 ((h.on _ _ _).1 b).1 g
    have r : ∀ k, (ζ ^ k).1 = x₀ (w ^ k) := fun k => by rw [map_pow, aux_sym_5404, hω]; rfl
    obtain ⟨y₁, c1, rfl, c2⟩ := aux_sym_6921 (aux_sym_5049 v x) x₀ (aux_sym_5049 v x') aux_sym_8407 aux_sym_6691 (fun τ => (congrArg _ (τ.2.2 x _ _ b)).trans (r _))
      fun τ => (congrArg _ (τ.2.2 x' _ _ b')).trans (r _)
    refine ⟨(y₁.comp B.subtype).codRestrict v.V fun r => AuxNs462.T.mem_of_alg_hom_lem_6 (aux_sym_6390.aux_sym_1455.aux_lem_4247 fin (y₁.comp B.subtype) v.V.toSubring
      (fun _ m => (sup_le (fun _ ⟨r, e⟩ => e ▸ (congrArg (· ∈ v.V) (aux_decl_138 c1 r)).mpr (x r).2) fun _ ⟨r, e⟩ => e ▸
        (congrArg (· ∈ v.V) (aux_decl_138 c2 r)).mpr (x' r).2 : j.range ⊔ j'.range ≤ v.V.toSubring.comap (y₁.comp B.subtype)) m) r) v.V fun r => r.2,
      Subtype.ext (aux_sym_5404.trans hω), RingHom.ext fun r => Subtype.ext (aux_decl_138 c1 r), RingHom.ext fun r => Subtype.ext (aux_decl_138 c2 r), ?_⟩
    have := aux_decl_370 (cm y₁) aux_sym_9087
    rw [c1, c2] at this
    rw [aux_eq_lem_12289, ← Matrix.mul_assoc, e'] at t
    exact aux_decl_336 (a.fr _ _ _ b).2.1.1 (t.symm.trans (this.trans (congrArg _ ((h.on _ _ _).1 b).2.symm)))
  · have h_step_18956 : ∀ b, d₀ i (μ (inclusion δ.aux_sym_8942.le ((W.P δ.j).t b))) = if i = b then 1 else 0 := fun b => ((aux_sym_1403.ext i).1 _).trans (by
      rw [((A.aux_sym_4369 _).2.1.dt i b).1]; split_ifs <;> simp)
    obtain ⟨d, d1, d2, d3⟩ := dq (a.d i) (d₀ i) (.mk' (fun f => ∑ l, β (d₀ i (μ' (inclusion δ'.aux_sym_8942.le ((W.P δ'.j).t l)))) * j' (a'.d l f))
      fun f g => by simp [mul_add, Finset.sum_add_distrib]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp; ring) (fun b => by
        rw [hd' _ μ' _ b, map_sum, AddMonoidHom.mk'_apply]
        exact Finset.sum_congr rfl fun l _ => (congrArg _ ((congrArg (fun r => (j' r).1) (hd'.eq (φ := ι'.comp δ'.lam)
          (fun b => (congrArg _ (h'.t b).1).symm.trans (a'.dt l b)) b)).trans (aux_decl_138 e2 _))).trans (map_mul β _ _).symm)
      (fun o => ⟨aux_eq_zero_lem_1720 _ n0 o.2.1, aux_sym_1254 _ _⟩) (fun o => ⟨by simp [aux_eq_zero_lem_1720 _ n0 o.2.1], aux_sym_1254 _ _⟩)
      fun b => ⟨aux_sym_5370 i b, hd.eq (φ := ι.comp δ.lam) (fun b => (congrArg _ (h.t b).1).symm.trans (a.dt i b)) b, hd.eq h_step_18956 b⟩
    replace d3 : ∀ f, d (j' f) = ∑ l, d (j' (a'.t l)) * j' (a'.d l f) := fun f => (d3 f).trans (by
      rw [AddMonoidHom.mk'_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * _) ((d2 _).symm.trans (congrArg d ((aux_decl_138 f2 _).trans
        (congrArg (fun r => (j' r).1) (h'.t l).1.symm)))))
    obtain ⟨k₀, t⟩ := aux_sym_4795 fun l => all (d (j' (a'.t l)))
    obtain ⟨k₁, d', t⟩ := h_step_10505 d k₀ (fun r => d1 r ▸ mul_mem (pow_mem (natCast_mem _ p) _) (j _).2) fun r =>
      (congrArg (_ * · ∈ B) (d3 r)).mpr (by
        rw [Finset.mul_sum]; exact sum_mem fun l _ => mul_assoc (G := Q) _ _ _ ▸ mul_mem (t l) (j' _).2)
    have t' : ∀ f, (p : Q) ^ k₁ * d (j' f) = ∑ l, (d' (j' (a'.t l))).1 * j' (a'.d l f) := fun f => by
      simp only [d3 f, t, Finset.mul_sum, mul_assoc]
    refine ⟨k₁, d', fun f => Subtype.ext ((t _).trans (congrArg _ (d1 f))), fun f => Subtype.ext ((t _).trans ((t' f).trans (by
      simp [mul_comm]))), (eq_of_subring_lem aux_sym_4538).2 d' (((p : Q) ^ k₁) • d) _ _ t ?_⟩
    convert aux_sym_8806 (((p : Q) ^ k₁) • d) _ _ (sum_of_ring_hom_lem_3 (ι := Unit) (fun _ => (h.t i).2) (c := fun _ => (p : Q) ^ k₁) fun f =>
      (congrArg _ (d1 f)).trans (Fintype.sum_unique fun _ : Unit => _).symm) (sum_of_ring_hom_lem_3 (fun l => (h'.t l).2) t') fun b => by
        simp [d2, h_step_18956] using 4 <;> ext <;> simp
  obtain ⟨y, rfl⟩ := ring_hom_eq_lem_59 u all x (p0 F)
  obtain ⟨i, ε, t⟩ := aux_sym_111 z.inj (y.comp β)
  let G := fun l => (pr i).rangeRestrict (μ' (inclusion δ'.aux_sym_8942.le ⟨_, A.aux_mem_lem_1739 l⟩))
  have hG : ∀ l, (G l).1 = (W.ζ (α i) (W.i δ'.j))⁻¹ * W.ζ (α i) l := fun l =>
    (aux_decl_138 (z.m' i) _).trans ((A.aux_eq_lem_4550 (hα i).1 _ _).trans (div_eq_inv_mul _ _))
  have r : ∀ l, ε (G l) = y (j' (ι' (δ'.φ ⟨_, A.aux_mem_lem_1739 l⟩))) := fun l => (aux_decl_138 t _).trans (congrArg y (aux_decl_138 f2 _))
  replace r : ∀ l, ε (G l) = (y.comp B.subtype) (j' (f l)) * ε (G i₀) := fun l => by
    rw [r, r, ← ((sat D C s K W _ H N A p v P _ _ δ' a' ι' h').2.2.1 (fun l => ⟨_, A.aux_mem_lem_1739 l⟩) fun _ => rfl).2 i₀ f co l, map_mul]
    exact map_mul y _ _
  obtain ⟨T, hT, g⟩ := aux_sym_6101 D C s K W _ H N A p v P δ.j _ _ _ G _ (hα i).1 (δ.aux_sym_8942.le.trans (z.aux_sym_60 i).1) hG F O ε
    (fun b m => h_step_7809 t b m ▸ aux_sym_8180 _) (fun b b' m g => h_step_7809 t b (m ▸ A.aux_mem_lem_64 b') ▸ (O.valuation_eq_one_iff _).1
      ((un b' _ m g).map (((y.comp B.subtype).comp j).codRestrict O aux_sym_8180))) ⟨W.i δ'.j, by
      rw [show G _ = 1 from Subtype.ext ((hG _).trans (inv_mul_cancel₀ (A.aux_ne_zero_lem_500 (hα i).1 (A.aux_sym_1398 _)))), map_one]; exact one_ne_zero⟩
  refine ⟨T, hT, fun l m => ⟨left_ne_zero_of_mul (r l ▸ (g l m).1), fun l' => ?_⟩⟩
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (r l ▸ (g l m).1)), ← r, ← r]
  exact (g l m).2 l'

end aux_sym_6671.aux_sym_2206.AuxNs2828
