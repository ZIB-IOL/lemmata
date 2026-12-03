module

public import Lemmata.AlgebraicSymmetricEF.Defs

@[expose] public section

/-!
# Weakly symmetric extensions

A weakly symmetric extension of a set `P`, on whose space a group `G` acts, is a symmetric
extension for a second group `Gt` that acts on the space of `P` through a surjective
homomorphism `α : Gt → G`. The points of its polyhedron that are fixed by the kernel of `α` form
a symmetric extension of `P` for the group `G` itself, with at most as many inequalities
(Proposition 2.10 of the paper). The kernel `K` is finite, so points can be averaged over it.
The group `G` acts on the orbits of `K` on the inequalities, and on the space by an affine map
that agrees with the action of a preimage on the points fixed by `K`.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations MulAction

variable {Gt G κ E F : Type*} [Group Gt] [Group G] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-! ### Averages over a subgroup -/

section Average

variable (ρ : Gt →* (F ≃ᵃ[ℝ] F)) (K : Subgroup Gt) [Fintype K]

omit [AddCommGroup F] [Module ℝ F] in
theorem sum_inv_card : ∑ _h : K, (Fintype.card K : ℝ)⁻¹ = 1 := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hK.ne']

/-- The average of the images of a point under the subgroup `K`, as an affine map. -/
noncomputable def subgroupAverage : F →ᵃ[ℝ] F where
  toFun x := ∑ h : K, (Fintype.card K : ℝ)⁻¹ • ρ (h : Gt) x
  linear := ∑ h : K, (Fintype.card K : ℝ)⁻¹ • ((ρ (h : Gt)).linear : F →ₗ[ℝ] F)
  map_vadd' p v := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, vadd_eq_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e := (ρ (h : Gt)).map_vadd p v
    rw [vadd_eq_add, vadd_eq_add] at e
    rw [e, smul_add]

theorem subgroupAverage_apply (x : F) :
    subgroupAverage ρ K x = ∑ h : K, (Fintype.card K : ℝ)⁻¹ • ρ (h : Gt) x := rfl

/-- The average is fixed by the subgroup. -/
theorem apply_subgroupAverage {h : Gt} (hh : h ∈ K) (x : F) :
    ρ h (subgroupAverage ρ K x) = subgroupAverage ρ K x := by
  have e := affineMap_sum_smul (ρ h).toAffineMap (fun _ : K => (Fintype.card K : ℝ)⁻¹)
    (fun h' : K => ρ (h' : Gt) x) (sum_inv_card K)
  change (ρ h).toAffineMap (∑ h' : K, (Fintype.card K : ℝ)⁻¹ • ρ (h' : Gt) x) =
    ∑ h' : K, (Fintype.card K : ℝ)⁻¹ • ρ (h' : Gt) x
  rw [e, ← Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : K))
    fun h' : K => (Fintype.card K : ℝ)⁻¹ • ρ (h' : Gt) x]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul]
  rfl

/-- The average of a point that is fixed by the subgroup is the point. -/
theorem subgroupAverage_of_fixed {x : F} (hx : ∀ h ∈ K, ρ h x = x) :
    subgroupAverage ρ K x = x := by
  rw [subgroupAverage_apply, Finset.sum_congr rfl fun h _ => by rw [hx h h.2],
    ← Finset.sum_smul, sum_inv_card, one_smul]

omit [Fintype K] in
/-- The points fixed by a normal subgroup are mapped to such points by the group. -/
theorem fixed_apply [hK : K.Normal] (g : Gt) {x : F} (hx : ∀ h ∈ K, ρ h x = x) :
    ∀ h ∈ K, ρ h (ρ g x) = ρ g x := by
  intro h hh
  have e : h * g = g * (g⁻¹ * h * g) := by group
  have h2 : ρ (h * g) x = ρ g (ρ (g⁻¹ * h * g) x) := by
    rw [e, map_mul]
    rfl
  have h3 : ρ (h * g) x = ρ h (ρ g x) := by
    rw [map_mul]
    rfl
  rw [← h3, h2, hx _ (hK.conj_mem' h hh g)]

/-- The affine map that agrees with `ρ g` on the points fixed by `K` and is the identity on the
differences of a point and its average. -/
noncomputable def fixedActionMap (g : Gt) : F →ᵃ[ℝ] F :=
  (ρ g).toAffineMap.comp (subgroupAverage ρ K) + (AffineMap.id ℝ F - subgroupAverage ρ K)

theorem fixedActionMap_apply (g : Gt) (x : F) :
    fixedActionMap ρ K g x = ρ g (subgroupAverage ρ K x) + (x - subgroupAverage ρ K x) := rfl

theorem fixedActionMap_of_fixed (g : Gt) {x : F} (hx : ∀ h ∈ K, ρ h x = x) :
    fixedActionMap ρ K g x = ρ g x := by
  rw [fixedActionMap_apply, subgroupAverage_of_fixed ρ K hx, sub_self, add_zero]

theorem fixedActionMap_of_mem {h : Gt} (hh : h ∈ K) (x : F) : fixedActionMap ρ K h x = x := by
  rw [fixedActionMap_apply, apply_subgroupAverage ρ K hh]
  abel

theorem subgroupAverage_fixedActionMap [K.Normal] (g : Gt) (x : F) :
    subgroupAverage ρ K (fixedActionMap ρ K g x) = ρ g (subgroupAverage ρ K x) := by
  have hfix : ∀ h ∈ K, ρ h (subgroupAverage ρ K x) = subgroupAverage ρ K x := fun h hh =>
    apply_subgroupAverage ρ K hh x
  have h1 : subgroupAverage ρ K (ρ g (subgroupAverage ρ K x)) = ρ g (subgroupAverage ρ K x) :=
    subgroupAverage_of_fixed ρ K (fixed_apply ρ K g hfix)
  have h2 : (subgroupAverage ρ K).linear (x - subgroupAverage ρ K x) = 0 := by
    have := (subgroupAverage ρ K).linear_apply_vsub x (subgroupAverage ρ K x)
    rw [vsub_eq_sub, vsub_eq_sub, subgroupAverage_of_fixed ρ K hfix, sub_self] at this
    exact this
  rw [fixedActionMap_apply, add_comm, ← vadd_eq_add, AffineMap.map_vadd, h2, h1, vadd_eq_add,
    zero_add]

theorem fixedActionMap_mul [K.Normal] (a b : Gt) (x : F) :
    fixedActionMap ρ K (a * b) x = fixedActionMap ρ K a (fixedActionMap ρ K b x) := by
  rw [fixedActionMap_apply ρ K a, subgroupAverage_fixedActionMap, fixedActionMap_apply ρ K b,
    fixedActionMap_apply, map_mul]
  change ρ a (ρ b (subgroupAverage ρ K x)) + _ = _
  abel

theorem fixedActionMap_one (x : F) : fixedActionMap ρ K 1 x = x :=
  fixedActionMap_of_mem ρ K K.one_mem x

/-- The action of the group on the space that agrees with `ρ` on the points fixed by the normal
subgroup `K`, and in which `K` acts trivially. -/
noncomputable def fixedAction [K.Normal] : Gt →* (F ≃ᵃ[ℝ] F) where
  toFun g := AffineEquiv.ofBijective (φ := fixedActionMap ρ K g)
    (Function.bijective_iff_has_inverse.mpr ⟨fixedActionMap ρ K g⁻¹,
      fun x => by rw [← fixedActionMap_mul, inv_mul_cancel, fixedActionMap_one],
      fun x => by rw [← fixedActionMap_mul, mul_inv_cancel, fixedActionMap_one]⟩)
  map_one' := by
    ext x
    exact fixedActionMap_one ρ K x
  map_mul' a b := by
    ext x
    exact fixedActionMap_mul ρ K a b x

theorem fixedAction_apply [K.Normal] (g : Gt) (x : F) :
    fixedAction ρ K g x = fixedActionMap ρ K g x := rfl

theorem ker_le_ker_fixedAction [K.Normal] : K ≤ (fixedAction ρ K).ker := fun h hh => by
  rw [MonoidHom.mem_ker]
  ext x
  exact fixedActionMap_of_mem ρ K hh x

end Average

/-! ### The action on the orbits of a normal subgroup -/

section Orbits

variable [MulAction Gt κ] (K : Subgroup Gt) [hK : K.Normal]

/-- The group acts on the orbits of a normal subgroup. -/
instance orbitQuotientAction : MulAction Gt (orbitRel.Quotient K κ) where
  smul g := Quotient.map' (fun k => g • k) (by
    rintro _ k ⟨⟨h, hh⟩, rfl⟩
    refine ⟨⟨g * h * g⁻¹, hK.conj_mem h hh g⟩, ?_⟩
    change (g * h * g⁻¹) • g • k = g • h • k
    rw [smul_smul, inv_mul_cancel_right, mul_smul])
  one_smul q := by
    induction q using Quotient.inductionOn' with
    | _ k => exact congrArg Quotient.mk'' (one_smul Gt k)
  mul_smul a b q := by
    induction q using Quotient.inductionOn' with
    | _ k => exact congrArg Quotient.mk'' (mul_smul a b k)

theorem smul_orbitQuotient (g : Gt) (k : κ) :
    g • (Quotient.mk'' k : orbitRel.Quotient K κ) = Quotient.mk'' (g • k) := rfl

/-- The normal subgroup acts trivially on its orbits. -/
theorem smul_orbitQuotient_of_mem {h : Gt} (hh : h ∈ K) (q : orbitRel.Quotient K κ) :
    h • q = q := by
  induction q using Quotient.inductionOn' with
  | _ k =>
    rw [smul_orbitQuotient]
    exact Quotient.sound' ⟨⟨h, hh⟩, rfl⟩

end Orbits

section KernelOrbits

variable [MulAction Gt κ] {α : Gt →* G} (hα : Function.Surjective α)

omit hα in
/-- The kernel acts trivially on its orbits. -/
theorem ker_le_ker_toPermHom (α : Gt →* G) :
    α.ker ≤ (MulAction.toPermHom Gt (orbitRel.Quotient α.ker κ)).ker := fun h hh => by
  rw [MonoidHom.mem_ker]
  ext q
  exact smul_orbitQuotient_of_mem α.ker hh q

/-- The image of a surjective homomorphism acts on the orbits of its kernel. -/
@[reducible] noncomputable def kernelOrbitAction : MulAction G (orbitRel.Quotient α.ker κ) :=
  MulAction.compHom _ (α.liftOfSurjective hα
    ⟨MulAction.toPermHom Gt (orbitRel.Quotient α.ker κ), ker_le_ker_toPermHom α⟩)

theorem kernelOrbitAction_smul (g : Gt) (k : κ) :
    letI := kernelOrbitAction (κ := κ) hα
    α g • (Quotient.mk'' k : orbitRel.Quotient α.ker κ) = Quotient.mk'' (g • k) := by
  have h := MonoidHom.liftOfRightInverse_comp_apply α (Function.surjInv hα)
    (Function.rightInverse_surjInv hα)
    ⟨MulAction.toPermHom Gt (orbitRel.Quotient α.ker κ), ker_le_ker_toPermHom α⟩ g
  exact DFunLike.congr_fun h (Quotient.mk'' k)

end KernelOrbits

/-! ### The symmetric extension on the fixed points -/

section Main

/-- The points fixed by a subgroup form an affine subspace. -/
def fixedSubspace (ρ : Gt →* (F ≃ᵃ[ℝ] F)) (K : Subgroup Gt) : AffineSubspace ℝ F where
  carrier := {x | ∀ h ∈ K, ρ h x = x}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ h₁ h₂ h₃ h hh
    have e : ρ h (c • (p₁ -ᵥ p₂) +ᵥ p₃) = c • (ρ h p₁ -ᵥ ρ h p₂) +ᵥ ρ h p₃ := by
      have e' := (ρ h).toAffineMap.map_vadd p₃ (c • (p₁ -ᵥ p₂))
      rw [map_smul, AffineMap.linear_apply_vsub] at e'
      exact e'
    rw [e, h₁ h hh, h₂ h hh, h₃ h hh]

/-- Two affine functions that agree on a set agree on its affine span. -/
theorem eq_on_affineSpan {R : Set F} {f g : F →ᵃ[ℝ] ℝ} (h : ∀ x ∈ R, f x = g x) {x : F}
    (hx : x ∈ affineSpan ℝ R) : f x = g x := by
  have hle : affineSpan ℝ R ≤ zeroLocus (fun _ : Unit => f - g) :=
    affineSpan_le.mpr fun y hy => by
      rw [SetLike.mem_coe, mem_zeroLocus]
      intro _
      rw [AffineMap.coe_sub, Pi.sub_apply, h y hy, sub_self]
  have h0 := mem_zeroLocus.mp (hle hx) ()
  rw [AffineMap.coe_sub, Pi.sub_apply] at h0
  exact sub_eq_zero.mp h0

variable [MulAction Gt κ] {κ' : Type*}

/-- **The restriction to the fixed points of the kernel.** Let `κ'` be a set on which `G` acts,
with a map `q` from the inequalities onto `κ'` that is compatible with the actions and whose
fibres lie in orbits of the kernel, and let `out` choose an inequality in every fibre. Then the
points of the polyhedron of a weakly symmetric extension that are fixed by the kernel form a
symmetric extension, with the chosen inequalities. -/
theorem weakly_symmetric_aux [act : MulAction G κ'] (α : Gt →* G) [Fintype α.ker]
    (hα : Function.Surjective α) (q : κ → κ') (out : κ' → κ) (hout : ∀ k', q (out k') = k')
    (hq : ∀ (g : Gt) (k : κ), α g • q k = q (g • k))
    (hfib : ∀ k : κ, ∃ h ∈ α.ker, h • k = out (q k))
    {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E}
    {ρ : Gt →* (F ≃ᵃ[ℝ] F)} {η : G →* (E ≃ᵃ[ℝ] E)}
    (hext : IsSymmetricExtension Gt P L s π ρ (η.comp α)) :
    ∃ (L' : AffineSubspace ℝ F) (ρ' : G →* (F ≃ᵃ[ℝ] F)), L' ≤ L ∧
      polyhedron L' (fun k' => s (out k')) =
        {x | x ∈ polyhedron L s ∧ ∀ h ∈ α.ker, ρ h x = x} ∧
      (∀ g, ∀ x ∈ polyhedron L' (fun k' => s (out k')), ρ' (α g) x = ρ g x) ∧
      IsSymmetricExtension G P L' (fun k' => s (out k')) π ρ' η := by
  obtain ⟨R, hRdef⟩ : ∃ R : Set F, R = {x | x ∈ polyhedron L s ∧ ∀ h ∈ α.ker, ρ h x = x} :=
    ⟨_, rfl⟩
  have hRmem : ∀ x, x ∈ R ↔ x ∈ polyhedron L s ∧ ∀ h ∈ α.ker, ρ h x = x := fun x => by
    rw [hRdef]
    rfl
  -- the affine span of the fixed points
  have hL : affineSpan ℝ R ≤ L := affineSpan_le.mpr fun x hx => ((hRmem x).mp hx).1.1
  have hfixed : ∀ x ∈ affineSpan ℝ R, ∀ h ∈ α.ker, ρ h x = x := by
    have hle : affineSpan ℝ R ≤ fixedSubspace ρ α.ker :=
      affineSpan_le.mpr fun x hx => ((hRmem x).mp hx).2
    exact fun x hx => hle hx
  -- the inequalities of an orbit of the kernel agree on the span
  have hagree : ∀ k : κ, ∀ x ∈ affineSpan ℝ R, s (out (q k)) x = s k x := by
    intro k x hx
    obtain ⟨h, hh, e⟩ := hfib k
    refine eq_on_affineSpan (fun y hy => ?_) hx
    have h1 := hext.2.2.1 h k y ((hRmem y).mp hy).1
    rw [((hRmem y).mp hy).2 h hh] at h1
    rw [← e, h1]
  have hpoly : polyhedron (affineSpan ℝ R) (fun k' => s (out k')) = R := by
    ext x
    rw [mem_polyhedron, hRmem, mem_polyhedron]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨⟨hL hx, fun k => by rw [← hagree k x hx]; exact hs (q k)⟩, hfixed x hx⟩
    · rintro ⟨⟨hxL, hs⟩, hxfix⟩
      exact ⟨subset_affineSpan ℝ R ((hRmem x).mpr ⟨⟨hxL, hs⟩, hxfix⟩), fun k' => hs _⟩
  -- the fixed points are mapped to fixed points
  have hstable : ∀ (g : Gt), ∀ x ∈ R, ρ g x ∈ R := fun g x hx =>
    (hRmem _).mpr ⟨hext.polyhedron_stable g x ((hRmem x).mp hx).1,
      fixed_apply ρ α.ker g ((hRmem x).mp hx).2⟩
  -- the action of the quotient
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : G →* (F ≃ᵃ[ℝ] F), ∀ g, ρ' (α g) = fixedAction ρ α.ker g :=
    ⟨α.liftOfSurjective hα ⟨fixedAction ρ α.ker, ker_le_ker_fixedAction ρ α.ker⟩, fun g =>
      MonoidHom.liftOfRightInverse_comp_apply α _ _ _ g⟩
  have hact : ∀ g, ∀ x ∈ R, ρ' (α g) x = ρ g x := fun g x hx => by
    rw [hρ', fixedAction_apply, fixedActionMap_of_fixed ρ α.ker g ((hRmem x).mp hx).2]
  -- the image of the fixed points
  have himage : π '' R = P := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hext.1]
      exact ⟨x, ((hRmem x).mp hx).1, rfl⟩
    · intro p hp
      rw [← hext.1] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      refine ⟨subgroupAverage ρ α.ker y, (hRmem _).mpr ⟨?_, fun h hh =>
        apply_subgroupAverage ρ α.ker hh y⟩, ?_⟩
      · exact (convex_polyhedron L s).sum_mem
          (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_inv_card α.ker)
          fun h _ => hext.polyhedron_stable (h : Gt) y hy
      · rw [subgroupAverage_apply, affineMap_sum_smul π _ _ (sum_inv_card α.ker)]
        have e : ∀ h : α.ker, π (ρ (h : Gt) y) = π y := fun h => by
          rw [hext.2.2.2 (h : Gt) y hy, MonoidHom.comp_apply, MonoidHom.mem_ker.mp h.2, map_one]
          rfl
        rw [Finset.sum_congr rfl fun h _ => by rw [e h], ← Finset.sum_smul, sum_inv_card,
          one_smul]
  refine ⟨affineSpan ℝ R, ρ', hL, by rw [hpoly, hRdef], fun g x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpoly] at hx
    exact hact g x hx
  · change π '' polyhedron (affineSpan ℝ R) (fun k' => s (out k')) = P
    rw [hpoly, himage]
  · intro g x hx
    rw [hpoly] at hx
    obtain ⟨g, rfl⟩ := hα g
    rw [hact g x hx]
    exact subset_affineSpan ℝ R (hstable g x hx)
  · intro g k' x hx
    rw [hpoly] at hx
    obtain ⟨g, rfl⟩ := hα g
    rw [hact g x hx]
    have h1 : α g • k' = q (g • out k') := by rw [← hq, hout]
    rw [h1, hagree (g • out k') _ (subset_affineSpan ℝ R (hstable g x hx))]
    exact hext.2.2.1 g (out k') x ((hRmem x).mp hx).1
  · intro g x hx
    rw [hpoly] at hx
    obtain ⟨g, rfl⟩ := hα g
    rw [hact g x hx]
    exact hext.2.2.2 g x ((hRmem x).mp hx).1

universe w in
omit [MulAction Gt κ] in
/-- **Proposition 2.10.** The points of the polyhedron of a weakly symmetric extension that are
fixed by the kernel form a symmetric extension with at most as many inequalities. -/
theorem weakly_symmetric {κ : Type w} [MulAction Gt κ] [Finite Gt] [Fintype κ] (α : Gt →* G)
    (hα : Function.Surjective α)
    {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E}
    {ρ : Gt →* (F ≃ᵃ[ℝ] F)} {η : G →* (E ≃ᵃ[ℝ] E)}
    (hext : IsSymmetricExtension Gt P L s π ρ (η.comp α)) :
    ∃ (κ' : Type w) (_ : Fintype κ') (_ : MulAction G κ') (L' : AffineSubspace ℝ F)
      (s' : κ' → F →ᵃ[ℝ] ℝ) (ρ' : G →* (F ≃ᵃ[ℝ] F)),
      Fintype.card κ' ≤ Fintype.card κ ∧ L' ≤ L ∧ (∀ k', ∃ k, s' k' = s k) ∧
      polyhedron L' s' = {x | x ∈ polyhedron L s ∧ ∀ h ∈ α.ker, ρ h x = x} ∧
      (∀ g, ∀ x ∈ polyhedron L' s', ρ' (α g) x = ρ g x) ∧
      IsSymmetricExtension G P L' s' π ρ' η := by
  classical
  have : Fintype α.ker := Fintype.ofFinite _
  obtain ⟨L', ρ', hL, hpoly, hact, hsym⟩ := weakly_symmetric_aux
    (act := kernelOrbitAction (κ := κ) hα) α hα
    (Quotient.mk'' : κ → orbitRel.Quotient α.ker κ) Quotient.out (fun k' => Quotient.out_eq' k')
    (fun g k => kernelOrbitAction_smul hα g k)
    (fun k => by
      obtain ⟨⟨h, hh⟩, e⟩ := Quotient.mk_out' (s₁ := orbitRel α.ker κ) k
      exact ⟨h, hh, e⟩) hext
  exact ⟨orbitRel.Quotient α.ker κ, inferInstance, kernelOrbitAction hα, L',
    fun k' => s k'.out, ρ', Fintype.card_le_of_surjective _ Quotient.mk''_surjective, hL,
    fun k' => ⟨_, rfl⟩, hpoly, hact, hsym⟩

end Main

end Lemmata.AlgebraicSymmetricEF.Proof
