import Proofs.MvPolynomial.MvpolyComplexFinset11
import Proofs.MvPolynomial.MvpolyComplexFinsetNeZero2
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero4
import Proofs.Complex.ComplexLe4

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_6742
open aux_sym_9078 aux_sym_2832.aux_sym_604 MvPolynomial AuxNs893
open aux_sym_3620 (E aux_sym_4831 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 AuxNs781)
open aux_sym_2832.aux_sym_220 (aux_sym_840)
open aux_sym_9078.F (aux_sym_4243)
attribute [local irreducible] aux_sym_3620.E aux_sym_4729.A
variable {P κ : Type} [Fintype κ] {j : ℕ} {Y V : Set P} {𝒯 : Finset (Finset κ)} {θ : P → κ → ℂ}

theorem aux_sym_8808 (G : aux_sym_2832.AuxStruct184) (fx : aux_sym_4831) (aux_sym_1573 : AuxNs4987) (p1 : aux_sym_3096.aux_sym_918) (aux_sym_1403 : F.AuxNs400 Y θ 𝒯) (hV : F.auxDef_14139 Y (aux_sym_4243 θ) V) {R v e w : ℕ}
    (ev : F.dim Y (aux_sym_4243 θ) V = v) (hd : AuxNs6861 θ v e V) (h_step_33566 : aux_sym_3620.aux_sym_6058 R) (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (aux_sym_10146 : 1 + (v + 1) * e ≤ R) (aux_sym_10046 : 1 + j ≤ R)
    (cc : Fin (w + 2) → Fin j → κ) : ∃ H : MvPolynomial (Fin (w + 2)) ℤ, H ≠ 0 ∧ aux_sym_8115 (E 2 R) H ∧ (∃ k, H.IsHomogeneous k) ∧
      ∀ p ∈ aux_sym_861 j V, aeval (aux_sym_9569 θ p ∘ cc) H = 0 := by
  subst ev
  obtain ⟨-, c₀, I, aux_sym_8407, aux_sym_6691⟩ := aux_decl_33 G aux_sym_1403 hV hd
  obtain ⟨h_step_53088, aux_sym_6072⟩ := aux_lem_30084 aux_sym_1403 j
  choose f f1 f2 aux_sym_2616 using aux_sym_6691
  choose y hy using f2
  have nd : ∀ c, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (e + 1) ∧ (∃ T ∈ V, eval (θ T) Q ≠ 0) ∧ ∀ T, eval (θ T) Q ≠ 0 →
      θ T c₀ ≠ 0 ∧ f c (fun o => o.elim (y c none) fun l => F.aux_sym_138 θ c₀ T (I l)) ≠ 0 := fun c => by
    have e1 : ∀ {σ : Type} (g : _ → σ), AuxNs217 e fun x : σ → ℂ => f c fun o => o.elim (y c none) fun l => x (g l) := fun g => by
      obtain ⟨R, a, b⟩ := (f1 c).aux_sym_60 (fun o => o.elim (.inl (y c none)) fun l => .inr (g l))
      exact ⟨R, a, fun x => (congrArg (f c) (funext fun o => by cases o <;> rfl)).trans (b x)⟩
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (e1 I).hom c₀
    obtain ⟨T, t1, t2, aux_sym_9222⟩ := aux_sym_8407 _ _ (e1 id) ⟨fun l => y c (some l), fun z => hy c
      ((congrArg (f c) (funext fun o => by cases o <;> rfl)).trans z)⟩
    exact ⟨Q, aux_sym_1323, ⟨T, t1, fun z => aux_sym_9222 ((aux_sym_1492 _).1 z t2)⟩, fun T z => Classical.not_imp.1 fun u => z ((aux_sym_1492 _).2 u)⟩
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using nd
  obtain ⟨s, -, hs⟩ := mvpoly_finset_le_lem_7 (Fin (w + 2)) (E 2 R)
  obtain ⟨p, m, g⟩ := gen aux_sym_6072 fx (aux_lem_18387 aux_sym_1403 fun _ => hV)
    (𝒮 := (Set.range fun x : Fin j × κ => Set.univ.pi fun l => {z ∈ Y | l = x.1 → eval (θ z) (Q x.2) = 0}) ∪
      (fun H => {p ∈ aux_sym_861 j Y | True → eval (aux_sym_9569 θ p) (rename cc (map (Int.castRingHom ℂ) H)) = 0}) ''
        {H | H ∈ s ∧ ∃ k, H.IsHomogeneous k})
    ((Set.countable_range _).union ((s.countable_toSet.mono fun _ a => a.1).image _)) (by
      rintro _ (⟨x, rfl⟩ | ⟨H, ⟨-, k, h⟩, rfl⟩)
      exacts [aux_lem_22001 aux_sym_1403 fun l => aux_sym_1794 θ (aux_sym_1323 _) _, aux_sym_1794 _ (h.map _).rename_isHomogeneous _])
  have aux_sym_1612 := fun i => aux_sym_840 hV.1 (m i trivial)
  have nz : ∀ i c, eval (θ (p i)) (Q c) ≠ 0 := fun i c z =>
    let ⟨T, t1, t2⟩ := aux_sym_1492 c
    t2 ((g _ (Or.inl ⟨(i, c), rfl⟩) (fun l _ => ⟨aux_sym_1612 l, fun u => u ▸ z⟩) (a := fun _ => T) (fun _ _ => t1) i trivial).2 rfl)
  have n0 := fun i => (aux_sym_4257 c₀ _ (nz i c₀)).1
  obtain ⟨H, h0, h1, h2, h3⟩ := aux_sym_187 aux_sym_1573 G.f.fld_1575 p1 h_step_33566 f1 (fun c => y c none) I hw c1 c2 aux_sym_10146 aux_sym_10046 (y := fun i => F.aux_sym_138 θ c₀ (p i))
    (fun i c => ⟨aux_sym_2616 c _ (m i trivial) (n0 i), (aux_sym_4257 c _ (nz i c)).2⟩) cc (∏ i, θ (p i) c₀)
  have ev : ∀ q : Fin j → P, eval (aux_sym_9569 θ q) (rename cc (map (Int.castRingHom ℂ) H)) = aeval (aux_sym_9569 θ q ∘ cc) H := fun q =>
    (eval_rename _ _ _).trans (aux_lem_6541 _ _)
  refine ⟨H, h0, h1, h2, fun q hq => (ev q).symm.trans ((g _ (Or.inr ⟨H, ⟨hs H h1, h2⟩, rfl⟩)
    ⟨fun i _ => aux_sym_1612 i, fun _ => (ev p).trans ((congrArg (aeval · H) (funext fun l => ?_)).trans h3)⟩ hq).2 trivial)⟩
  change ∏ i, θ (p i) (cc l i) = (∏ i, θ (p i) c₀) * ∏ i, θ (p i) (cc l i) / θ (p i) c₀
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (n0 i)).symm

theorem aux_sym_216 (fx : aux_sym_4831) (aux_sym_1403 : F.AuxNs400 Y θ 𝒯) {aux_sym_1043 aux_sym_10315 : Set P → Prop} (s1 : F.auxDef_10868 Y (aux_sym_4243 θ) aux_sym_1043) (s2 : F.auxDef_10868 Y (aux_sym_4243 θ) aux_sym_10315)
    {s μ ω ω' : ℕ} {h_step_11405 h_step_34343} (h : aux_sym_4191 Y θ aux_sym_1043 aux_sym_10315 j s h_step_11405 h_step_34343) (hV : F.auxDef_14139 Y (aux_sym_4243 θ) V) {Z : Set (Fin j → P)}
    (hj : μ + s < j) (aux_sym_7073 : AuxNs5875.auxDef_13222 (aux_sym_861 j Y) (aux_sym_9569 θ) h_step_11405 ω Z) (l : ω ≤ ω') (c0 : Fintype.card (Fin j → κ) + 2 ≤ ω') (h_step_46414 : aux_sym_861 j V ⊆ Z)
    (aux_sym_5989 : ∀ W ⊆ Z, F.auxDef_14139 (aux_sym_861 j Y) (aux_sym_4243 (aux_sym_9569 θ)) W → F.dim (aux_sym_861 j Y) (aux_sym_4243 (aux_sym_9569 θ)) W ≤ μ + j * F.dim Y (aux_sym_4243 θ) V) :
    ∃ Q : MvPolynomial κ ℂ, (∃ k ≤ ω * ω' ^ AuxNs893.A.aux_sym_2730 (Fintype.card (Fin j → κ)), Q.IsHomogeneous k) ∧ (∃ p ∈ V, eval (θ p) Q ≠ 0) ∧
      ∀ W, F.auxDef_14139 Y (aux_sym_4243 θ) W → W ⊆ V → F.aux_sym_3781 Y (aux_sym_4243 θ) aux_sym_1043 W < F.aux_sym_3781 Y (aux_sym_4243 θ) aux_sym_1043 V → ∀ p ∈ W, eval (θ p) Q = 0 := by
  classical
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := aux_sym_7073
  obtain ⟨h_step_53088, aux_sym_6072⟩ := aux_lem_30084 aux_sym_1403 j
  have no := (fx.fld_1818 _ _ _ _ _ aux_sym_6072).1
  have aux_sym_6281 := (fx.fld_1254 _ _ _ (fx.fld_1818 _ _ _ _ _ aux_sym_1403).1).2.2.2.1
  have mn' := (fx.fld_1254 _ _ _ no).2.2.2.1
  have aux_sym_10007 : ∀ W, F.auxDef_14139 (aux_sym_861 j Y) (aux_sym_4243 (aux_sym_9569 θ)) W → ∃ p ∈ W, h_step_11405 (h_step_34343 p) ∧ W ⊆ h_step_34343 p := fun W u =>
    let ⟨p, a, b⟩ := gen aux_sym_6072 fx u h.aux_sym_4293.1 fun S m => (h.sub S m).1
    have c := (h.aux_sym_4293.2 p (aux_sym_840 u.1 a)).1
    ⟨p, a, c.1, b _ c.1 c.2⟩
  obtain ⟨U, hU⟩ := s2.2 V hV
  obtain ⟨T, hT⟩ := s1.2 U (s2.1 U hU.1.1)
  have aux_sym_1632 := aux_lem_18387 (j := j) aux_sym_1403 fun _ => hV
  obtain ⟨p₀, g1, -, g2⟩ := aux_sym_10007 _ aux_sym_1632
  have lo := h.low V U p₀ hV hU (fun i => g1 i trivial) g2
  have ex : ∀ W ∈ aux_sym_9003.toFinset.filter fun W => p₀ ∉ W, ∃ (Q : MvPolynomial (Fin j → κ) ℂ) (k : ℕ), k ≤ ω' ^ AuxNs893.A.aux_sym_2730 (Fintype.card (Fin j → κ)) ∧
      Q.IsHomogeneous k ∧ eval (aux_sym_9569 θ p₀) Q ≠ 0 ∧ ∀ q ∈ W, eval (aux_sym_9569 θ q) Q = 0 := fun W m => by
    obtain ⟨m1, aux_sym_1112⟩ := Finset.mem_filter.1 m
    have aux_sym_9946 := aux_sym_9003.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := AuxNs893.A.aux_sym_1960 fx aux_sym_6072 aux_sym_9946.1 c0 (AuxNs893.A.AuxNs6861.mono (aux_sym_2337 W aux_sym_9946) l)
    by_contra hc
    exact aux_sym_1112 (c2.superset ⟨aux_sym_840 aux_sym_1632.1 g1, fun Q hQ => by_contra fun z => let ⟨⟨k, a, b⟩, _⟩ := c1 Q hQ
      hc ⟨Q, k, a, b, z, fun T hT => (c2.subset hT).2 Q hQ⟩⟩)
  choose! Θ k aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 using ex
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := of_mvpoly_complex_lem_65 (IsHomogeneous.prod _ Θ k aux_sym_5555) g1 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 aux_sym_3657)
    (S := {y | ∃ W, (F.auxDef_14139 Y (aux_sym_4243 θ) W ∧ W ⊆ V ∧ F.aux_sym_3781 Y (aux_sym_4243 θ) aux_sym_1043 W < F.aux_sym_3781 Y (aux_sym_4243 θ) aux_sym_1043 V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using fun i => hτ i trivial
    have aux_sym_5994 := aux_lem_18387 aux_sym_1403 fun i => (hW i).1
    obtain ⟨p, h1, h2, h3⟩ := aux_sym_10007 _ aux_sym_5994
    obtain ⟨W', aux_sym_2416, aux_sym_3055, aux_sym_9490⟩ := aux_le_lem_9893 fx.fld_1254 no h_step_11405 aux_sym_5994 ((Set.pi_mono fun i _ => (hW i).2.1).trans h_step_46414)
    have aux_sym_5687 : W' ∈ aux_sym_9003.toFinset.filter fun W => p₀ ∉ W := Finset.mem_filter.2 ⟨aux_sym_9003.mem_toFinset.2 aux_sym_3055, fun m => by
      choose S hS using fun i => s1.2 _ (hW i).1
      have aux_sym_10817 := hU.1.2.trans hT.1.2
      obtain ⟨p', r1, r2⟩ := h.up U S p hU.1.1 (fun i => ⟨(hS i).1.1, hU.1.2 ((hW i).2.1 (h1 i trivial)), (hS i).1.2 (h1 i trivial)⟩)
        T hT fun i => (hS i).2 ⟨hT.1.1, (hW i).2.1.trans aux_sym_10817⟩
      have aux_sym_1252 := (h.aux_sym_4293.2 p' fun i _ => (r1 i).1).1
      have e1 := mn' _ _ ((h.aux_sym_4293.2 p (aux_sym_840 aux_sym_5994.1 h1)).2 ⟨aux_sym_1252.1, aux_mem_lem_939 (h.sub _ aux_sym_1252.1).1 (aux_sym_840 aux_sym_5994.1 h1) aux_sym_1252.2 fun i => (r1 i).2⟩)
      have e2 : ∑ i, ((F.dim Y (aux_sym_4243 θ) (S i) : ℤ) + F.dim Y (aux_sym_4243 θ) U - F.dim Y (aux_sym_4243 θ) T) ≤
          ∑ i, ((F.dim Y (aux_sym_4243 θ) (W i) : ℤ) + (F.dim Y (aux_sym_4243 θ) U - F.dim Y (aux_sym_4243 θ) V - 1)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨S', a, b, c⟩ := (aux_le_lem_2222 (Y := Y) (𝓕 := aux_sym_4243 θ) (hS i).1.1 (hS i).1.2).2
        have := aux_sym_6281 _ _ ((hS i).2 ⟨a, b⟩)
        have := (aux_le_lem_2222 (Y := Y) (𝓕 := aux_sym_4243 θ) hT.1.1 aux_sym_10817).1
        have := (hW i).2.2
        omega
      rw [Finset.sum_add_distrib (f := fun i => (F.dim Y (aux_sym_4243 θ) (W i) : ℤ)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, mul_sub, mul_sub, mul_one, ← Nat.cast_mul, ← Nat.cast_mul] at e2
      have aux_sym_7858 := sum_le_lem_202 aux_sym_1403 fx _ W (fun i => (hW i).1) le_rfl
      have aux_sym_755 := (aux_le_lem_2222 (Y := aux_sym_861 j Y) (𝓕 := aux_sym_4243 (aux_sym_9569 θ)) h2 h3).1
      obtain ⟨q, -, a, b⟩ := aux_sym_10007 _ aux_sym_3055.1
      obtain ⟨S', a', b', aux_sym_6595⟩ := (aux_le_lem_2222 (Y := aux_sym_861 j Y) (𝓕 := aux_sym_4243 (aux_sym_9569 θ)) a b).2
      have aux_sym_8197 := lo.trans (mn' _ _ ((h.aux_sym_4293.2 p₀ (aux_sym_840 aux_sym_1632.1 g1)).2 ⟨a', b' m⟩))
      have h_step_33036 := aux_sym_5989 W' aux_sym_3055.2.1 aux_sym_3055.1
      have aux_sym_8291 := (Nat.cast_le.2 e1).trans (r2.trans (add_le_add le_rfl e2))
      omega⟩
    rw [map_prod]
    exact Finset.prod_eq_zero aux_sym_5687 (aux_sym_9236 W' aux_sym_5687 _ (aux_sym_2416 fun i _ => hτ i))
  refine ⟨Q, ⟨_, (Finset.sum_le_card_nsmul _ _ _ aux_sym_5336).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)), aux_sym_1323⟩, aux_sym_1492,
    fun W a b c y m => aux_sym_4257 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ aux_sym_9003] at aux_sym_6212

theorem aux_le_lem_9369 {k R : ℕ} (b : aux_sym_3620.aux_sym_6058 R) (l : k ≤ 999 := by norm_num) : E k R ≤ aux_sym_4729.A 3 R :=
  have : 65536 ≤ R := b
  (aux_le_lem_10503 (by omega) (by omega)).trans ((show ack 6 R = aux_sym_4729.A 1 R by unfold aux_sym_4729.A; rfl).le.trans (aux_le_lem_6523 (by norm_num) R))

theorem aux_lem_15213 (G : aux_sym_2832.AuxStruct184) (fx : aux_sym_4831) (aux_sym_1573 : AuxNs4987) (p1 : aux_sym_3096.aux_sym_918) (p2 : aux_sym_3096.aux_sym_3199) : aux_sym_4376 := by
  intro P κ _ Y θ 𝒯 aux_sym_1043 aux_sym_10315 b c aux_sym_1403 s1 s2 _ hb hn _ H d V hV hd
  have B : aux_sym_3620.aux_sym_6058 (d + b) := le_trans hb le_add_self
  have a1 : ∀ {k}, Le k (d + b) (Fintype.card κ) := Le.aux_decl_256 (hn.trans le_add_self)
  have a2 : ∀ {k}, Le k (d + b) (F.dim Y (aux_sym_4243 θ) V) := Le.aux_decl_256 (((aux_decl_33 G aux_sym_1403 hV hd).1.trans hn).trans le_add_self)
  have a3 : ∀ {k}, Le k (d + b) d := Le.aux_decl_256 le_self_add
  generalize ev : F.dim Y (aux_sym_4243 θ) V = v at hd a2
  have aux_sym_6438 : Le 3 (d + b) ((d + 1) ^ (v + 1)) := (a3.add Le.aux_sym_373).pow (a2.add Le.aux_sym_373)
  obtain ⟨μ, hμ⟩ : ∃ μ, Fintype.card κ * (d + 1) ^ (v + 1) = μ := ⟨_, rfl⟩
  have aux_sym_6135 : Le 4 (d + b) μ := hμ ▸ a1.mul aux_sym_6438
  obtain ⟨j, hj⟩ : ∃ j, μ + b + 1 = j := ⟨_, rfl⟩
  have aux_sym_1912 : Le 6 (d + b) j := hj ▸ (aux_sym_6135.add (Le.aux_decl_256 le_add_self)).add Le.aux_sym_373
  have a7 : Le 9 (d + b) (μ + j * v + 2) := Le.add (Le.add aux_sym_6135.mono (aux_sym_1912.mul a2)) Le.aux_sym_373
  have aux_sym_10581 : Fintype.card (Fin j → κ) ≤ E 1 (d + b) := aux_sym_10407 B (by simpa using (a1.pow aux_sym_1912).mono (k := 99))
  choose Φ aux_sym_1305 f1 f2 aux_sym_2616 using aux_sym_8808 (j := j) (w := μ + j * v) G fx aux_sym_1573 p1 aux_sym_1403 hV ev hd (B.E 1) (hμ ▸ le_rfl)
    (aux_sym_10407 B (Le.add a7.mono (Le.mul aux_sym_1912.mono a1))) (aux_sym_10407 B aux_sym_6438.mono) (aux_sym_10407 B (Le.add Le.aux_sym_373 (Le.mul (Le.add a2 Le.aux_sym_373) a3)))
    (aux_sym_10407 B (Le.add Le.aux_sym_373 aux_sym_1912.mono))
  rw [show E 2 (E 1 (d + b)) = E 3 (d + b) from aux_sym_3620.aux_eq_lem_9873 2 1 _] at f1
  obtain ⟨h_step_11405, h_step_34343, h, aux_sym_7073⟩ := H (aux_sym_4729.A 3 (d + b)) j ((aux_sym_10407 B aux_sym_1912.mono).trans (aux_le_lem_9369 B))
  obtain ⟨h_step_53088, aux_sym_6072⟩ := aux_lem_30084 aux_sym_1403 j
  replace aux_sym_7073 := aux_sym_7073 (Set.range fun cc => rename (Sum.inr ∘ cc) (Φ cc)) (by
    rintro _ ⟨cc, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, (f2 cc).imp fun k u => ?_⟩
    · rw [aeval_rename]
      refine (p2 _ _ _ (2 ^ E 3 (d + b)) (f1 cc).1 (fun m => by exact_mod_cast (f1 cc).2 m) _ ρ r1 fun i => r2 _).trans
        (mul_le_mul ?_ (pow_le_pow_right₀ r1 (aux_le_lem_9369 B)) (by positivity) (by positivity))
      have : (E 3 (d + b) + 1) ^ (μ + j * v + 2) * 2 ^ E 3 (d + b) ≤ 2 ^ aux_sym_4729.A 3 (d + b) := ((aux_sym_302 (k := 3) B (Le.mul (Le.pow
        (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.aux_decl_256 (aux_sym_3620.up (aux_sym_10407 B a7.mono)))) (Le.pow Le.aux_sym_373 (Le.aux_decl_256 le_rfl)))).trans
        (aux_le_lem_9369 B)).trans Nat.lt_two_pow_self.le
      rw [Fintype.card_fin]
      exact_mod_cast this
    · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ (Fin j → κ) → ℕ) = 1 from funext (by rintro (i | i); exacts [i.elim0, rfl])]
      exact u.rename_isHomogeneous)
  beta_reduce
  generalize c (aux_sym_4729.A 3 (d + b)) = ω at aux_sym_7073 ⊢
  have l : d + b ≤ ω + d + b := by omega
  have B' := B.mono l
  have aux_sym_6807 := aux_sym_10581.trans (aux_sym_3620.aux_le_lem_7464 1 l)
  have a0 : ω ≤ E 1 (ω + d + b) := aux_sym_3620.aux_sym_8093 1 (by omega)
  have key := aux_sym_216 (μ := μ) fx aux_sym_1403 s1 s2 h hV (by omega) aux_sym_7073 (a0.trans le_self_add) (Nat.add_le_add_right aux_sym_6807 2)
  rw [ev] at key
  obtain ⟨Q, ⟨k, q0, aux_sym_1323⟩, aux_sym_1492⟩ := key (fun p m => ⟨aux_sym_840 (aux_lem_18387 aux_sym_1403 fun _ => hV).1 m, by
      rintro _ ⟨cc, rfl⟩
      rw [aeval_rename]
      exact aux_sym_2616 cc p m⟩) fun W u w => aux_le_lem_110 aux_sym_6072 fx w fun cc =>
    ⟨map (Int.castRingHom ℂ) (Φ cc), fun z => aux_sym_1305 cc (map_injective _ Int.cast_injective (z.trans (map_zero _).symm)),
      (f2 cc).imp fun _ a => a.map _, fun p m => (aux_lem_6541 _ _).trans (by
        have := (u m).2 _ ⟨cc, rfl⟩
        rw [aeval_rename] at this
        exact this)⟩
  exact ⟨Q, ⟨⟨k, q0.trans ((aux_sym_302 (k := 1) B' (Le.mul (Le.aux_decl_256 a0) (Le.pow (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.mul (Le.pow Le.aux_sym_373
    (Le.mul (Le.add (Le.aux_decl_256 aux_sym_6807) Le.aux_sym_373) (Le.add (Le.aux_decl_256 aux_sym_6807) Le.aux_sym_373))) (Le.pow (Le.add (Le.aux_decl_256 aux_sym_6807) Le.aux_sym_373) Le.aux_sym_373))))).trans
    (aux_le_lem_9369 (k := 1 + 1) B' (by norm_num))), aux_sym_1323⟩, fun _ => trivial⟩, aux_sym_1492⟩
end AuxNs5875.aux_sym_6742
